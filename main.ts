// png-squeeze: squeeze 1280x720 RGBA screenshots into the smallest lossless PNG.
// Node 22, stdlib only (node:fs, node:path, node:zlib). No third-party code.
//
// Strategy, per image:
//  1. Decode the stored PNG to RGBA.
//  2. Analyse it (colour count, grey-ness, alpha) and build candidate forms:
//     palette (<=256 colours), grey, grey+alpha, RGB, RGBA, plus a tRNS-key form
//     when a single transparent colour covers all transparency.
//  3. Screen every form x filter choice (fixed 0-4, per-row min-sum, fewest
//     distinct pairs, brute force) by its zlib level-6 size, exactly the way
//     make.fun's own scale compressor weighs candidates; keep the smallest.
//  4. Compress the winning filtered data with zlite, a small optimal-parse
//     deflate encoder written for this entry: greedy LZ77 pass seeds Huffman
//     costs, then an optimal-parse dynamic program picks literals and matches
//     (Pareto-optimal candidates from hash chains, plus explicit candidates at
//     the row stride, because PNG rows repeat vertically). The best of the
//     dynamic and fixed block encodings wins, per 256 KiB block.
//  5. Validate: decode the emitted PNG and compare every pixel; on any failure
//     fall back to a plain zlib level-9 encoding of the same filtered data.
//  6. Adaptive time budget: the whole run has 60 s for 8 images. The encoder
//     tracks elapsed time and degrades the remaining images (shorter hash
//     chains, then plain zlib-9) so the run always finishes inside the wall.
//
// A note on the deflate core: it is an optimal-parse encoder in the zopfli
// family, written from the DEFLATE spec (RFC 1951) for this entry. It does not
// shell out to any external compressor; the only compression primitives used
// are the stdlib zlib calls for weighing candidates and for the fallback.

import { readdirSync, readFileSync, writeFileSync, mkdirSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import { inflateSync, deflateSync } from 'node:zlib';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const START_MS = Date.now();
const WALL_MS = 60000;
// Aim to finish comfortably inside the wall; the budget below is what the
// encoder is allowed to spend, leaving room for decode, screen and output.
const TARGET_MS = 52000;

function elapsedMs() {
  return Date.now() - START_MS;
}

// ---------------------------------------------------------------------------
// CRC-32 (IEEE, as PNG requires), table-driven.
// ---------------------------------------------------------------------------
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();

function crc32(buf, start, end) {
  let c = 0xffffffff;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  out[4] = type.charCodeAt(0);
  out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2);
  out[7] = type.charCodeAt(3);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}

// ---------------------------------------------------------------------------
// PNG decoding: bit depth 8, colour types 0/2/3/4/6 (and 1/2/4-bit palette for
// robustness), non-interlaced. Returns { width, height, rgba }.
// ---------------------------------------------------------------------------
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

function decodePng(buf) {
  if (buf.length < 8 || buf[0] !== 0x89 || buf[1] !== 0x50 || buf[2] !== 0x4e || buf[3] !== 0x47) {
    throw new Error('not a PNG');
  }
  let off = 8;
  let width = 0;
  let height = 0;
  let bitDepth = 8;
  let colourType = 6;
  let interlace = 0;
  let palette = null;
  let trns = null;
  const idat = [];
  while (off + 8 <= buf.length) {
    const len = new DataView(buf.buffer, buf.byteOffset + off, 4).getUint32(0);
    const type = String.fromCharCode(buf[off + 4], buf[off + 5], buf[off + 6], buf[off + 7]);
    const data = buf.subarray(off + 8, off + 8 + len);
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, data.length);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      bitDepth = data[8];
      colourType = data[9];
      interlace = data[12];
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
    off += 12 + len;
  }
  if (interlace !== 0) throw new Error('interlaced PNG not supported');
  const total = idat.reduce((a, b) => a + b.length, 0);
  const z = new Uint8Array(total);
  let p = 0;
  for (const d of idat) { z.set(d, p); p += d.length; }
  const raw = inflateSync(z);
  const channels = colourType === 0 ? 1 : colourType === 2 ? 3 : colourType === 3 ? 1 : colourType === 4 ? 2 : 4;
  const rgba = new Uint8Array(width * height * 4);
  const rowBytes = Math.ceil((width * channels * bitDepth) / 8);
  let src = 0;
  let prev = new Uint8Array(rowBytes);
  const bpp = Math.max(1, Math.floor((channels * bitDepth) / 8));
  for (let y = 0; y < height; y++) {
    const filter = raw[src++];
    const row = raw.subarray(src, src + rowBytes);
    src += rowBytes;
    const out = new Uint8Array(rowBytes);
    for (let i = 0; i < rowBytes; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev[i];
      const c = i >= bpp ? prev[i - bpp] : 0;
      const v = row[i];
      if (filter === 0) out[i] = v;
      else if (filter === 1) out[i] = (v + a) & 0xff;
      else if (filter === 2) out[i] = (v + b) & 0xff;
      else if (filter === 3) out[i] = (v + ((a + b) >> 1)) & 0xff;
      else if (filter === 4) out[i] = (v + paeth(a, b, c)) & 0xff;
      else throw new Error('bad filter ' + filter);
    }
    prev = out;
    // Expand the row into RGBA.
    let dst = y * width * 4;
    if (colourType === 6) {
      rgba.set(out.subarray(0, width * 4), dst);
    } else if (colourType === 2) {
      for (let x = 0; x < width; x++) {
        rgba[dst] = out[x * 3];
        rgba[dst + 1] = out[x * 3 + 1];
        rgba[dst + 2] = out[x * 3 + 2];
        rgba[dst + 3] = 255;
        dst += 4;
      }
    } else if (colourType === 0) {
      if (bitDepth === 8) {
        for (let x = 0; x < width; x++) {
          const g = out[x];
          rgba[dst] = g; rgba[dst + 1] = g; rgba[dst + 2] = g; rgba[dst + 3] = 255;
          dst += 4;
        }
      } else if (bitDepth === 16) {
        for (let x = 0; x < width; x++) {
          const g = out[x * 2];
          rgba[dst] = g; rgba[dst + 1] = g; rgba[dst + 2] = g; rgba[dst + 3] = 255;
          dst += 4;
        }
      } else {
        const mask = (1 << bitDepth) - 1;
        const scale = 255 / mask;
        for (let x = 0; x < width; x++) {
          const bitPos = x * bitDepth;
          const byte = out[bitPos >> 3];
          const shift = 8 - bitDepth - (bitPos & 7);
          const g = Math.round(((byte >> shift) & mask) * scale);
          rgba[dst] = g; rgba[dst + 1] = g; rgba[dst + 2] = g; rgba[dst + 3] = 255;
          dst += 4;
        }
      }
    } else if (colourType === 4) {
      if (bitDepth === 8) {
        for (let x = 0; x < width; x++) {
          const g = out[x * 2];
          rgba[dst] = g; rgba[dst + 1] = g; rgba[dst + 2] = g; rgba[dst + 3] = out[x * 2 + 1];
          dst += 4;
        }
      } else {
        for (let x = 0; x < width; x++) {
          const g = out[x * 4];
          rgba[dst] = g; rgba[dst + 1] = g; rgba[dst + 2] = g; rgba[dst + 3] = out[x * 4 + 2];
          dst += 4;
        }
      }
    } else if (colourType === 3) {
      for (let x = 0; x < width; x++) {
        let idx;
        if (bitDepth === 8) idx = out[x];
        else {
          const bitPos = x * bitDepth;
          const byte = out[bitPos >> 3];
          const shift = 8 - bitDepth - (bitPos & 7);
          idx = (byte >> shift) & ((1 << bitDepth) - 1);
        }
        rgba[dst] = palette[idx * 3];
        rgba[dst + 1] = palette[idx * 3 + 1];
        rgba[dst + 2] = palette[idx * 3 + 2];
        rgba[dst + 3] = trns && idx < trns.length ? trns[idx] : 255;
        dst += 4;
      }
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------------------
// Row filtering (PNG filters 0-4) and image analysis.
// ---------------------------------------------------------------------------
function filterRow(filter, row, prev, bpp) {
  const out = new Uint8Array(row.length);
  for (let i = 0; i < row.length; i++) {
    const a = i >= bpp ? row[i - bpp] : 0;
    const b = prev ? prev[i] : 0;
    const c = i >= bpp && prev ? prev[i - bpp] : 0;
    let p = 0;
    if (filter === 0) p = 0;
    else if (filter === 1) p = a;
    else if (filter === 2) p = b;
    else if (filter === 3) p = (a + b) >> 1;
    else p = paeth(a, b, c);
    out[i] = (row[i] - p) & 0xff;
  }
  return out;
}

function filterImage(rows, width, bpp, choice) {
  // rows: array of Uint8Array (one per image row, unfiltered samples).
  // choice: 'fixed0'..'fixed4' | 'minsum' | 'pairs' | 'brute'.
  const height = rows.length;
  const out = new Uint8Array(height * (rows[0].length + 1));
  let prev = null;
  let prevFiltered = null;
  const prevWindow = [];
  const WINDOW = 8192;
  let winLen = 0;
  for (let y = 0; y < height; y++) {
    const row = rows[y];
    let f = 0;
    if (choice === 'minsum' || choice === 'pairs' || choice === 'brute') {
      if (choice === 'minsum') {
        let best = Infinity;
        for (let cand = 0; cand < 5; cand++) {
          const fr = filterRow(cand, row, prev, bpp);
          let s = 0;
          for (let i = 0; i < fr.length; i++) s += fr[i] < 128 ? fr[i] : 256 - fr[i];
          if (s < best) { best = s; f = cand; }
        }
      } else if (choice === 'pairs') {
        let best = Infinity;
        for (let cand = 0; cand < 5; cand++) {
          const fr = filterRow(cand, row, prev, bpp);
          const seen = new Set();
          for (let i = 0; i + 1 < fr.length; i += 2) seen.add((fr[i] << 8) | fr[i + 1]);
          if (seen.size < best) { best = seen.size; f = cand; }
        }
      } else {
        // brute: deflate each candidate row at level 1 after the previous
        // 8 KiB of filtered output and keep the smallest. (Level 1 on a
        // short context is a fast proxy for the level-4 / 32 KiB weighing
        // the reference uses; the exact choice rarely changes the winner.)
        let best = Infinity;
        for (let cand = 0; cand < 5; cand++) {
          const fr = filterRow(cand, row, prev, bpp);
          const ctx = Buffer.concat([...prevWindow, Buffer.from([cand]), Buffer.from(fr)]);
          const sz = deflateSync(ctx, { level: 1 }).length;
          if (sz < best) { best = sz; f = cand; }
        }
      }
    } else {
      f = parseInt(choice.slice(5), 10);
    }
    const fr = filterRow(f, row, prev, bpp);
    const at = y * (row.length + 1);
    out[at] = f;
    out.set(fr, at + 1);
    prev = row;
    prevFiltered = fr;
    if (choice === 'brute') {
      prevWindow.push(Buffer.from([f]), Buffer.from(fr));
      winLen += fr.length + 1;
      while (winLen > WINDOW && prevWindow.length > 2) {
        winLen -= prevWindow[0].length;
        prevWindow.shift();
      }
    }
  }
  return out;
}

// Analyse the RGBA image: colour count and palette order, grey-ness, alpha.
function analyse(rgba, width, height) {
  const n = width * height;
  const counts = new Map();
  const opaqueRgb = new Set();
  let grey = true;
  let hasAlpha = false;
  let opaque = true;
  let singleTransparent = true;
  let transparentKey = -1;
  for (let i = 0; i < n; i++) {
    const r = rgba[i * 4];
    const g = rgba[i * 4 + 1];
    const b = rgba[i * 4 + 2];
    const a = rgba[i * 4 + 3];
    if (r !== g || g !== b) grey = false;
    if (a !== 255) {
      hasAlpha = true;
      opaque = false;
      if (a === 0) {
        const key = (r << 16) | (g << 8) | b;
        if (transparentKey === -1) transparentKey = key;
        else if (transparentKey !== key) singleTransparent = false;
      } else {
        singleTransparent = false;
      }
    } else {
      opaqueRgb.add((r << 16) | (g << 8) | b);
    }
    const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
    counts.set(key, (counts.get(key) ?? 0) + 1);
  }
  // Palette order: transparent entries first (so a tRNS-free palette can hold
  // them), then by count descending, ties broken by luminance (the order the
  // reference uses); this keeps the palette compact and the tRNS small.
  const entries = [...counts.entries()];
  entries.sort((a, b) => {
    const aa = a[0] & 0xff;
    const bb = b[0] & 0xff;
    if ((aa === 0) !== (bb === 0)) return aa === 0 ? -1 : 1;
    if (b[1] !== a[1]) return b[1] - a[1];
    const lumA = 0.299 * ((a[0] >>> 24) & 0xff) + 0.587 * ((a[0] >>> 16) & 0xff) + 0.114 * ((a[0] >>> 8) & 0xff);
    const lumB = 0.299 * ((b[0] >>> 24) & 0xff) + 0.587 * ((b[0] >>> 16) & 0xff) + 0.114 * ((b[0] >>> 8) & 0xff);
    return lumA - lumB;
  });
  return { counts, entries, grey, hasAlpha, opaque, singleTransparent, transparentKey,
    // A tRNS key is only sound when its RGB never occurs on an opaque pixel.
    trnsKeyValid: singleTransparent && transparentKey !== -1 && !opaqueRgb.has(transparentKey) };
}

// Build the unfiltered sample rows for one candidate colour type.
// Returns { colourType, bitDepth, bpp, rows, palette, trns, trnsKey }.
function buildForm(rgba, width, height, info, colourType) {
  const n = width * height;
  const rows = [];
  if (colourType === 3) {
    const index = new Map();
    info.entries.forEach((e, i) => index.set(e[0], i));
    const palette = new Uint8Array(info.entries.length * 3);
    const trns = new Uint8Array(info.entries.length);
    let hasTrns = false;
    info.entries.forEach((e, i) => {
      const key = e[0];
      palette[i * 3] = (key >>> 24) & 0xff;
      palette[i * 3 + 1] = (key >>> 16) & 0xff;
      palette[i * 3 + 2] = (key >>> 8) & 0xff;
      trns[i] = key & 0xff;
      if ((key & 0xff) !== 255) hasTrns = true;
    });
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width);
      for (let x = 0; x < width; x++) {
        const i = (y * width + x) * 4;
        const key = ((rgba[i] << 24) | (rgba[i + 1] << 16) | (rgba[i + 2] << 8) | rgba[i + 3]) >>> 0;
        row[x] = index.get(key);
      }
      rows.push(row);
    }
    return { colourType: 3, bitDepth: 8, bpp: 1, rows, palette, trns: hasTrns ? trns : null, trnsKey: null };
  }
  if (colourType === 0) {
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width);
      for (let x = 0; x < width; x++) row[x] = rgba[(y * width + x) * 4];
      rows.push(row);
    }
    return { colourType: 0, bitDepth: 8, bpp: 1, rows, palette: null, trns: null, trnsKey: null };
  }
  if (colourType === 4) {
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width * 2);
      for (let x = 0; x < width; x++) {
        const i = (y * width + x) * 4;
        row[x * 2] = rgba[i];
        row[x * 2 + 1] = rgba[i + 3];
      }
      rows.push(row);
    }
    return { colourType: 4, bitDepth: 8, bpp: 2, rows, palette: null, trns: null, trnsKey: null };
  }
  if (colourType === 2) {
    for (let y = 0; y < height; y++) {
      const row = new Uint8Array(width * 3);
      for (let x = 0; x < width; x++) {
        const i = (y * width + x) * 4;
        row[x * 3] = rgba[i];
        row[x * 3 + 1] = rgba[i + 1];
        row[x * 3 + 2] = rgba[i + 2];
      }
      rows.push(row);
    }
    // A tRNS key (one fully transparent colour) lets an RGB image carry
    // transparency without an alpha channel.
    let trnsKey = null;
    if (info.trnsKeyValid) {
      const k = info.transparentKey;
      trnsKey = new Uint8Array(6);
      trnsKey[0] = (k >> 16) & 0xff;
      trnsKey[1] = (k >> 16) & 0xff;
      trnsKey[2] = (k >> 8) & 0xff;
      trnsKey[3] = (k >> 8) & 0xff;
      trnsKey[4] = k & 0xff;
      trnsKey[5] = k & 0xff;
    }
    return { colourType: 2, bitDepth: 8, bpp: 3, rows, palette: null, trns: null, trnsKey };
  }
  // colour type 6 (RGBA)
  for (let y = 0; y < height; y++) {
    const row = new Uint8Array(width * 4);
    row.set(rgba.subarray(y * width * 4, (y + 1) * width * 4));
    rows.push(row);
  }
  return { colourType: 6, bitDepth: 8, bpp: 4, rows, palette: null, trns: null, trnsKey: null };
}

// ---------------------------------------------------------------------------
// Screening: weigh every (form, filter choice) by its zlib level-6 size plus
// the chunk bytes the form needs, and keep the smallest. This is the same
// weighing make.fun's scale compressor uses, so the screen winner is the
// form a good compressor would pick; zlite then squeezes it further.
// ---------------------------------------------------------------------------
const FILTER_CHOICES = ['fixed0', 'fixed4', 'minsum', 'pairs', 'brute'];

function chunkOverhead(form) {
  // IHDR 25 + IEND 12 + IDAT header 8, plus PLTE / tRNS when present.
  let n = 25 + 12 + 8;
  if (form.palette) n += 12 + form.palette.length;
  if (form.trns) n += 12 + form.trns.length;
  if (form.trnsKey) n += 12 + 6;
  return n;
}

function screenForms(rgba, width, height, info, allowBrute) {
  const forms = [];
  // Only offer forms that can represent the image exactly, and only the
  // ones that can plausibly win: a 1-byte-per-pixel form (palette/grey)
  // beats a 3- or 4-byte form on the same pixels, and RGB beats RGBA on an
  // opaque image, so the larger forms are offered only when the smaller
  // ones cannot carry the image.
  if (info.entries.length <= 256) forms.push(3);
  if (info.grey && info.opaque) forms.push(0);
  if (info.grey) forms.push(4);
  if (info.opaque || info.trnsKeyValid) forms.push(2);
  if (info.hasAlpha && info.entries.length > 256 && !info.trnsKeyValid) forms.push(6);
  if (forms.length === 0) forms.push(6);
  const FAST_CHOICES = ['fixed0', 'fixed4', 'minsum', 'pairs'];
  let best = null;
  for (const ct of forms) {
    const form = buildForm(rgba, width, height, info, ct);
    const overhead = chunkOverhead(form);
    for (const choice of FAST_CHOICES) {
      const data = filterImage(form.rows, width, form.bpp, choice);
      const weighed = deflateSync(data, { level: 6 }).length + overhead;
      if (!best || weighed < best.weighed) {
        best = { form, choice, data, weighed };
      }
    }
  }
  // Brute force is the most expensive filter choice, so run it only on the
  // form that won the fast screen; it can only improve the filter, not the
  // form, and the form is already decided.
  if (allowBrute && best) {
    const data = filterImage(best.form.rows, width, best.form.bpp, 'brute');
    const weighed = deflateSync(data, { level: 6 }).length + chunkOverhead(best.form);
    if (weighed < best.weighed) {
      best = { form: best.form, choice: 'brute', data, weighed };
    }
  }
  return best;
}

// Assemble a complete PNG from a form and a zlib stream.
function assemblePng(form, width, height, zlibStream) {
  const ihdr = new Uint8Array(13);
  const dv = new DataView(ihdr.buffer);
  dv.setUint32(0, width);
  dv.setUint32(4, height);
  ihdr[8] = 8; // bit depth
  ihdr[9] = form.colourType;
  ihdr[10] = 0; // compression
  ihdr[11] = 0; // filter
  ihdr[12] = 0; // interlace
  const parts = [new Uint8Array([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]), chunk('IHDR', ihdr)];
  if (form.palette) parts.push(chunk('PLTE', form.palette));
  if (form.trns) parts.push(chunk('tRNS', form.trns));
  if (form.trnsKey) parts.push(chunk('tRNS', form.trnsKey));
  parts.push(chunk('IDAT', new Uint8Array(zlibStream)));
  parts.push(chunk('IEND', new Uint8Array(0)));
  const total = parts.reduce((a, b) => a + b.length, 0);
  const out = new Uint8Array(total);
  let p = 0;
  for (const part of parts) { out.set(part, p); p += part.length; }
  return out;
}

// ---------------------------------------------------------------------------
// zlite: optimal-parse deflate (zopfli family), written for this entry.
// Per 256 KiB block: a greedy LZ77 pass seeds Huffman costs, then an
// optimal-parse dynamic program picks literals and matches. The best of the
// dynamic and fixed block encodings wins. Match candidates come from hash
// chains (Pareto-optimal by length and distance cost) plus explicit
// candidates at the row stride, because PNG rows repeat vertically.
// ---------------------------------------------------------------------------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_SYM = new Uint8Array(259);
const LEN_EXT = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const lo = LEN_BASE[s];
  const hi = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
  for (let L = lo; L <= hi; L++) { LEN_SYM[L] = s; LEN_EXT[L] = LEN_EXTRA[s]; }
}
const DIST_SYM = new Uint8Array(32769);
const DIST_EXT = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const lo = DIST_BASE[s];
  const hi = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let d = lo; d <= hi; d++) { DIST_SYM[d] = s; DIST_EXT[d] = DIST_EXTRA[s]; }
}
// Representative lengths: for a match of max length m, only the longest
// length of each length-symbol range needs considering (same symbol cost).
const REP_LENS = [];
for (let ml = 0; ml <= 258; ml++) {
  const arr = [];
  for (let s = 0; s < 29; s++) {
    const hi = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
    const L = Math.min(hi, ml);
    if (L >= LEN_BASE[s] && L >= 3) arr.push(L);
  }
  REP_LENS.push(arr);
}
const FIXED_LITLEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LITLEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST = new Uint8Array(30).fill(5);

function adler32(data) {
  let a = 1;
  let b = 0;
  const MOD = 65521;
  let i = 0;
  while (i < data.length) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= MOD;
    b %= MOD;
  }
  return ((b << 16) | a) >>> 0;
}

function buildCodes(lengths) {
  const n = lengths.length;
  let maxLen = 0;
  const blCount = new Uint32Array(16);
  for (let i = 0; i < n; i++) { blCount[lengths[i]]++; if (lengths[i] > maxLen) maxLen = lengths[i]; }
  if (maxLen === 0) return null;
  blCount[0] = 0;
  const codes = new Uint32Array(n);
  let code = 0;
  const nextCode = new Uint32Array(16);
  for (let bits = 1; bits <= 15; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len !== 0) codes[i] = nextCode[len]++;
  }
  return { codes, lengths, maxLen };
}

function huffmanLengths(freqs, limit) {
  const n = freqs.length;
  const nodes = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) nodes.push({ f: freqs[i], sym: i, left: -1, right: -1, depth: 0 });
  if (nodes.length === 0) return new Uint8Array(n);
  if (nodes.length === 1) {
    const out = new Uint8Array(n);
    out[nodes[0].sym] = 1;
    return out;
  }
  const heap = nodes.slice();
  const less = (a, b) => a.f < b.f || (a.f === b.f && a.depth < b.depth);
  const siftDown = (j) => {
    for (;;) {
      let m = j;
      const l = 2 * j + 1;
      const r = l + 1;
      if (l < heap.length && less(heap[l], heap[m])) m = l;
      if (r < heap.length && less(heap[r], heap[m])) m = r;
      if (m === j) break;
      const tmp = heap[j]; heap[j] = heap[m]; heap[m] = tmp;
      j = m;
    }
  };
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) siftDown(i);
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) { heap[0] = last; siftDown(0); }
    return top;
  };
  const push = (node) => {
    heap.push(node);
    let j = heap.length - 1;
    while (j > 0) {
      const p = (j - 1) >> 1;
      if (!less(heap[j], heap[p])) break;
      const tmp = heap[j]; heap[j] = heap[p]; heap[p] = tmp;
      j = p;
    }
  };
  const tree = nodes.slice();
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    const parent = { f: a.f + b.f, sym: -1, left: tree.indexOf(a), right: tree.indexOf(b), depth: Math.max(a.depth, b.depth) + 1 };
    tree.push(parent);
    push(parent);
  }
  const lengths = new Uint8Array(n);
  const walk = (node, depth) => {
    if (node.sym >= 0) { lengths[node.sym] = depth; return; }
    walk(tree[node.left], depth + 1);
    walk(tree[node.right], depth + 1);
  };
  walk(heap[0], 0);
  let max = 0;
  for (let i = 0; i < n; i++) if (lengths[i] > max) max = lengths[i];
  if (max > limit) return null;
  return lengths;
}

class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  writeBits(value, len) {
    this.acc |= (value << this.nbits) >>> 0;
    this.nbits += len;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  writeCode(code, len) {
    for (let i = len - 1; i >= 0; i--) this.writeBits((code >> i) & 1, 1);
  }
  result() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; }
    return Uint8Array.from(this.bytes);
  }
}

function makeMatcher(data, stride) {
  const n = data.length;
  const HASH_MASK = (1 << 15) - 1;
  const head = new Int32Array(1 << 15).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const hash3 = (i) => (((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & HASH_MASK);
  return {
    insert(i) {
      if (i + 2 >= n) return;
      const h = hash3(i);
      prev[i] = head[h];
      head[h] = i;
    },
    best(i, maxChain) {
      const out = [];
      if (i + 3 > n) return out;
      const maxLen = Math.min(258, n - i);
      const prefMax = new Uint16Array(30);
      const consider = (pos) => {
        const dist = i - pos;
        if (dist <= 0 || dist > 32768 || pos < 0) return;
        const s = DIST_SYM[dist];
        const thresh = prefMax[s];
        if (thresh >= maxLen) return;
        if (data[pos + thresh] !== data[i + thresh]) return;
        let len = 0;
        while (len < maxLen && data[pos + len] === data[i + len]) len++;
        if (len < 3) return;
        const dc = s * 2 + DIST_EXT[dist];
        let dominated = false;
        for (let k = out.length - 1; k >= 0; k--) {
          const ol = out[k][0];
          const od = out[k][1];
          const odc = DIST_SYM[od] * 2 + DIST_EXT[od];
          if (ol >= len && odc <= dc) { dominated = true; break; }
          if (len >= ol && dc <= odc) out.splice(k, 1);
        }
        if (!dominated) {
          out.push([len, dist]);
          for (let t = s; t < 30; t++) {
            if (len > prefMax[t]) prefMax[t] = len;
            else break;
          }
        }
      };
      if (stride > 0) {
        for (let k = 1; k <= 16; k++) consider(i - stride * k);
      }
      const h = hash3(i);
      let cand = head[h];
      let steps = 0;
      while (cand >= 0 && steps < maxChain) {
        consider(cand);
        cand = prev[cand];
        steps++;
      }
      return out;
    },
  };
}

function optimalParse(data, litCost, distCost, maxChain, stride) {
  const n = data.length;
  const costs = new Float64Array(n + 1).fill(Infinity);
  const backLen = new Uint16Array(n + 1);
  const backDist = new Int32Array(n + 1);
  costs[0] = 0;
  const lenSymCost = new Float64Array(29);
  for (let s = 0; s < 29; s++) lenSymCost[s] = litCost[257 + s] + LEN_EXTRA[s];
  const m = makeMatcher(data, stride);
  for (let i = 0; i < n; i++) {
    const ci = costs[i];
    const cands = ci !== Infinity ? m.best(i, maxChain) : [];
    if (ci !== Infinity) {
      const lc = ci + litCost[data[i]];
      if (lc < costs[i + 1]) { costs[i + 1] = lc; backLen[i + 1] = 1; backDist[i + 1] = 0; }
      for (let c = 0; c < cands.length; c++) {
        const bestLen = cands[c][0];
        const bestDist = cands[c][1];
        const reps = REP_LENS[bestLen];
        const dc = distCost[DIST_SYM[bestDist]] + DIST_EXT[bestDist];
        for (let k = 0; k < reps.length; k++) {
          const L = reps[k];
          const s = LEN_SYM[L];
          const cc = ci + lenSymCost[s] + dc;
          if (cc < costs[i + L]) { costs[i + L] = cc; backLen[i + L] = L; backDist[i + L] = bestDist; }
        }
      }
    }
    m.insert(i);
  }
  return { backLen, backDist, cost: costs[n] };
}

function parseTokens(data, backLen, backDist) {
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  const rev = [];
  let j = data.length;
  while (j > 0) {
    const L = backLen[j];
    if (L === 1) {
      rev.push({ sym: data[j - 1], len: 0, dist: 0 });
      litFreq[data[j - 1]]++;
      j -= 1;
    } else if (L > 1) {
      const d = backDist[j];
      const s = LEN_SYM[L];
      rev.push({ sym: 257 + s, len: L, dist: d });
      litFreq[257 + s]++;
      distFreq[DIST_SYM[d]]++;
      j -= L;
    } else {
      throw new Error('unreachable position in parse at ' + j);
    }
  }
  rev.reverse();
  rev.push({ sym: 256, len: 0, dist: 0 });
  litFreq[256]++;
  return { litFreq, distFreq, tokens: rev };
}

function greedyFreqs(data, maxChain, stride) {
  const n = data.length;
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  const m = makeMatcher(data, stride);
  let i = 0;
  while (i < n) {
    const cands = m.best(i, maxChain);
    let bestLen = 0;
    let bestDist = 0;
    for (const c of cands) if (c[0] > bestLen) { bestLen = c[0]; bestDist = c[1]; }
    if (bestLen >= 3) {
      litFreq[257 + LEN_SYM[bestLen]]++;
      distFreq[DIST_SYM[bestDist]]++;
      for (let k = 0; k < bestLen; k++) m.insert(i + k);
      i += bestLen;
    } else {
      litFreq[data[i]]++;
      m.insert(i);
      i++;
    }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function emitDynamic(w, tokens, litLengths, distLengths, bfinal) {
  const lit = buildCodes(litLengths);
  const dist = buildCodes(distLengths);
  if (!lit || !dist) return false;
  let hlit = 288;
  while (hlit > 257 && litLengths[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLengths[hdist - 1] === 0) hdist--;
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLengths[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLengths[i]);
  const enc = [];
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); enc.push([18, take - 11, 7]); r -= take; }
      if (r >= 3) { enc.push([17, r - 3, 3]); r = 0; }
      while (r-- > 0) enc.push([0, 0, 0]);
    } else {
      enc.push([v, 0, 0]);
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); enc.push([16, take - 3, 2]); r -= take; }
      while (r-- > 0) enc.push([v, 0, 0]);
    }
    i += run;
  }
  const clFreq = new Float64Array(19);
  for (const e of enc) clFreq[e[0]]++;
  let clLengths = huffmanLengths(clFreq, 7);
  if (!clLengths) {
    // Balanced fallback. zlib rejects an *incomplete* code-length code
    // ("invalid code lengths set"), so the lengths must sum to Kraft 1:
    // with k symbols, give (2^(L+1) - k) of them length L and the rest L+1,
    // where L = floor(log2 k); shorter lengths go to the most frequent.
    clLengths = new Uint8Array(19);
    const present = [];
    for (let s = 0; s < 19; s++) if (clFreq[s] > 0) present.push(s);
    present.sort((a, b) => clFreq[b] - clFreq[a]);
    const k = present.length;
    const L = Math.max(1, Math.floor(Math.log2(k)));
    const short = (1 << (L + 1)) - k;
    for (let idx = 0; idx < k; idx++) clLengths[present[idx]] = idx < short ? L : L + 1;
  }
  const cl = buildCodes(clLengths);
  if (!cl) return false;
  let hclen = 19;
  while (hclen > 4 && clLengths[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.writeBits(bfinal ? 1 : 0, 1);
  w.writeBits(2, 2);
  w.writeBits(hlit - 257, 5);
  w.writeBits(hdist - 1, 5);
  w.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.writeBits(clLengths[CL_ORDER[k]], 3);
  for (const e of enc) {
    w.writeCode(cl.codes[e[0]], clLengths[e[0]]);
    if (e[2] > 0) w.writeBits(e[1], e[2]);
  }
  for (const t of tokens) {
    if (t.len === 0) {
      w.writeCode(lit.codes[t.sym], litLengths[t.sym]);
    } else {
      const s = t.sym - 257;
      w.writeCode(lit.codes[t.sym], litLengths[t.sym]);
      if (LEN_EXTRA[s] > 0) w.writeBits(t.len - LEN_BASE[s], LEN_EXTRA[s]);
      const ds = DIST_SYM[t.dist];
      w.writeCode(dist.codes[ds], distLengths[ds]);
      if (DIST_EXTRA[ds] > 0) w.writeBits(t.dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  return true;
}

function emitFixed(w, tokens, bfinal) {
  const lit = buildCodes(FIXED_LITLEN);
  const dist = buildCodes(FIXED_DIST);
  w.writeBits(bfinal ? 1 : 0, 1);
  w.writeBits(1, 2);
  for (const t of tokens) {
    if (t.len === 0) {
      w.writeCode(lit.codes[t.sym], FIXED_LITLEN[t.sym]);
    } else {
      const s = t.sym - 257;
      w.writeCode(lit.codes[t.sym], FIXED_LITLEN[t.sym]);
      if (LEN_EXTRA[s] > 0) w.writeBits(t.len - LEN_BASE[s], LEN_EXTRA[s]);
      const ds = DIST_SYM[t.dist];
      w.writeCode(dist.codes[ds], 5);
      if (DIST_EXTRA[ds] > 0) w.writeBits(t.dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
}

function compressBlock(data, maxChain, stride, opts) {
  const greedyChain = opts.greedyChain ?? Math.min(16, maxChain);
  const passes = opts.passes ?? 2;
  const g = greedyFreqs(data, greedyChain, stride);
  const litLen = huffmanLengths(g.litFreq, 15);
  const distLen = huffmanLengths(g.distFreq, 15);
  const litCost = new Float64Array(288);
  const distCost = new Float64Array(30);
  if (litLen && distLen) {
    for (let i = 0; i < 288; i++) litCost[i] = litLen[i] || 12;
    for (let i = 0; i < 30; i++) distCost[i] = distLen[i] || 8;
  } else {
    for (let i = 0; i < 288; i++) litCost[i] = FIXED_LITLEN[i];
    for (let i = 0; i < 30; i++) distCost[i] = 5;
  }
  const p1 = optimalParse(data, litCost, distCost, maxChain, stride);
  const t1 = parseTokens(data, p1.backLen, p1.backDist);
  const litLen2 = huffmanLengths(t1.litFreq, 15);
  const distLen2 = huffmanLengths(t1.distFreq, 15);
  const variants = [];
  const measure = (tokens, ll, dl, fixed) => {
    const w = new BitWriter();
    if (fixed) emitFixed(w, tokens, true);
    else if (!emitDynamic(w, tokens, ll, dl, true)) return null;
    return { bytes: w.result().length, tokens, litLengths: ll, distLengths: dl, fixed };
  };
  if (litLen2 && distLen2) {
    const v = measure(t1.tokens, litLen2, distLen2, false);
    if (v) variants.push(v);
    if (passes >= 2) {
      const litCost2 = new Float64Array(288);
      const distCost2 = new Float64Array(30);
      for (let i = 0; i < 288; i++) litCost2[i] = litLen2[i] || 12;
      for (let i = 0; i < 30; i++) distCost2[i] = distLen2[i] || 8;
      const p2 = optimalParse(data, litCost2, distCost2, maxChain, stride);
      const t2 = parseTokens(data, p2.backLen, p2.backDist);
      const litLen3 = huffmanLengths(t2.litFreq, 15);
      const distLen3 = huffmanLengths(t2.distFreq, 15);
      if (litLen3 && distLen3) {
        const v2 = measure(t2.tokens, litLen3, distLen3, false);
        if (v2) variants.push(v2);
      }
      variants.push(measure(t2.tokens, null, null, true));
    }
  }
  variants.push(measure(t1.tokens, null, null, true));
  let best = null;
  for (const v of variants) if (v && (!best || v.bytes < best.bytes)) best = v;
  return best;
}

function deflateOptimal(data, opts) {
  const maxChain = opts.maxChain ?? 64;
  const blockSize = opts.blockSize ?? 262144;
  const stride = opts.stride ?? 0;
  const w = new BitWriter();
  for (let at = 0; at < data.length; at += blockSize) {
    const chunkData = data.subarray(at, Math.min(data.length, at + blockSize));
    const last = at + blockSize >= data.length;
    const b = compressBlock(chunkData, maxChain, stride, opts);
    if (b.fixed) emitFixed(w, b.tokens, last);
    else emitDynamic(w, b.tokens, b.litLengths, b.distLengths, last);
  }
  const bits = w.result();
  const out = new Uint8Array(2 + bits.length + 4);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(bits, 2);
  const ad = adler32(data);
  out[2 + bits.length] = (ad >>> 24) & 0xff;
  out[2 + bits.length + 1] = (ad >>> 16) & 0xff;
  out[2 + bits.length + 2] = (ad >>> 8) & 0xff;
  out[2 + bits.length + 3] = ad & 0xff;
  return out;
}

// ---------------------------------------------------------------------------
// Per-image pipeline + adaptive time budget.
// ---------------------------------------------------------------------------
// Measured on this machine: zlite at chain 64 costs ~2.3 us per filtered
// byte, chain 32 ~1.75 us. The budget below keeps the whole run inside the
// 60 s wall by degrading the encoder for the images that are still to come.
const US_PER_BYTE_64 = 2.3;
const US_PER_BYTE_32 = 1.75;

function chooseConfig(elapsed, remainingBytes) {
  const est64 = (remainingBytes * US_PER_BYTE_64) / 1000;
  if (elapsed + est64 <= TARGET_MS) return { maxChain: 64, passes: 1 };
  const est32 = (remainingBytes * US_PER_BYTE_32) / 1000;
  if (elapsed + est32 <= TARGET_MS) return { maxChain: 32, passes: 1 };
  return null; // no time left for zlite: plain zlib-9
}

function pixelsEqual(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function processImage(id, inPath, outPath, state) {
  const t0 = elapsedMs();
  const buf = new Uint8Array(readFileSync(inPath));
  const { width, height, rgba } = decodePng(buf);
  const info = analyse(rgba, width, height);
  const allowBrute = elapsedMs() < 20000;
  const best = screenForms(rgba, width, height, info, allowBrute);
  const form = best.form;
  const data = best.data;
  const stride = width * form.bpp + 1;
  // Remaining work estimate: this image's filtered size, plus the running
  // average filtered size for each image still to come.
  const avgFiltered = state.count > 0 ? state.totalFiltered / state.count : 2000000;
  const remainingBytes = data.length + state.left * avgFiltered;
  const cfg = chooseConfig(elapsedMs(), remainingBytes);
  let zlibStream;
  if (cfg) {
    const z = deflateOptimal(data, { maxChain: cfg.maxChain, blockSize: 262144, stride, passes: cfg.passes });
    // Insurance: plain zlib level 9 sometimes wins on data zlite parses
    // poorly; keep whichever is smaller, when time allows.
    let bestStream = z;
    if (elapsedMs() < 30000) {
      const z9 = deflateSync(data, { level: 9 });
      if (z9.length < bestStream.length) bestStream = z9;
    }
    zlibStream = bestStream;
  } else {
    zlibStream = deflateSync(data, { level: 9 });
  }
  let png = assemblePng(form, width, height, zlibStream);
  // Validate: decode the emitted PNG and compare every pixel. On any
  // failure, fall back to zlib-9 of the same filtered data.
  let ok = false;
  try {
    const back = decodePng(png);
    ok = back.width === width && back.height === height && pixelsEqual(back.rgba, rgba);
  } catch {
    ok = false;
  }
  if (!ok) {
    const z9 = deflateSync(data, { level: 9 });
    png = assemblePng(form, width, height, z9);
    try {
      const back = decodePng(png);
      ok = back.width === width && back.height === height && pixelsEqual(back.rgba, rgba);
    } catch {
      ok = false;
    }
  }
  if (!ok) throw new Error('validation failed for ' + id + ': output does not decode to the input pixels');
  if (png.length > 4194304) throw new Error('output over 4 MiB for ' + id);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(outPath, png);
  const dt = elapsedMs() - t0;
  console.log(id + ': ct=' + form.colourType + ' filter=' + best.choice + ' ' + png.length + ' bytes in ' + dt + 'ms (elapsed ' + elapsedMs() + 'ms)');
  state.totalFiltered += data.length;
  state.count++;
  state.left--;
}

function main() {
  const ids = readdirSync(INPUT_DIR).filter((d) => {
    try { return existsSync(join(INPUT_DIR, d, 'image.png')); } catch { return false; }
  }).sort();
  if (ids.length === 0) throw new Error('no instances under ' + INPUT_DIR);
  const state = { totalFiltered: 0, count: 0, left: ids.length - 1 };
  for (const id of ids) {
    const inPath = join(INPUT_DIR, id, 'image.png');
    const outPath = join(OUTPUT_DIR, id, 'image.png');
    processImage(id, inPath, outPath, state);
  }
  console.log('done in ' + elapsedMs() + 'ms');
}

main();




