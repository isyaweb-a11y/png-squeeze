[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/isyaweb-a11y/png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/isyaweb-a11y/png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

# png-squeeze — squeeze screenshots into the smallest PNG

Entry for the make.fun bounty **png-squeeze-01-run-20261127** ($100): a Node 22
program (`main.ts`, stdlib only) that losslessly re-encodes each 1280×720 RGBA
screenshot as the smallest PNG it can, inside a 60-second wall for all 8
instances.

## How it works

1. **Decode** the stored PNG to RGBA (own decoder: bit depth 8, colour types
   0/2/3/4/6, all five PNG filters).
2. **Analyse** the image — colour count and palette order, grey-ness, alpha —
   and build the candidate forms that can represent it exactly: palette
   (≤256 colours, transparent entries first), grey, grey+alpha, RGB (with a
   tRNS key when a single transparent colour covers all transparency), RGBA.
3. **Screen** every form × filter choice (fixed None/Paeth, per-row min-sum,
   fewest-distinct-pairs, brute force) by its zlib level-6 size plus chunk
   overhead, the same weighing make.fun's own scale compressor uses.
4. **Compress** the winner with **zlite**, an optimal-parse deflate encoder
   written for this entry (zopfli family, from the DEFLATE spec): a greedy
   LZ77 pass seeds Huffman costs, then an optimal-parse dynamic program picks
   literals and matches. Match candidates come from hash chains (Pareto-optimal
   by length and distance cost) plus explicit candidates at the row stride,
   because PNG rows repeat vertically. Best of dynamic/fixed encodings wins
   per 256 KiB block. Plain zlib level 9 is kept as a per-image fallback when
   it happens to be smaller.
5. **Validate**: every emitted PNG is decoded again and compared pixel by
   pixel; on any failure the entry falls back to zlib level 9.
6. **Adaptive time budget**: the encoder tracks elapsed time and degrades the
   remaining images (shorter hash chains, then plain zlib-9) so the run always
   finishes inside the 60 s wall.

## Measured results (kit practice set, kit scorer)

| instance | theme | bytes | points / 1000 |
|----------|-------|-------|---------------|
| i001 | flat | 11,155 | 784 |
| i002 | rich | 50,118 | 727 |
| i003 | alpha | 100,930 | 710 |
| i004 | grey | 102,564 | 715 |
| i005 | flat | 15,589 | 777 |
| i006 | rich | 172,773 | 712 |
| i007 | alpha | 59,880 | 712 |
| i008 | grey | 23,510 | 749 |

**Total score 735,574** (all 8 instances exact, `passed: 1`), in **42.6 s** on
this machine. For comparison on the same set: the house baseline
(fixed-paeth 1.0.0) scores ~420,000, make.fun's scale compressor scores
667,000 by construction, and the kit's own screen + zlib-9 scores ~703,000.
The zlite deflate beats zlib level 9 on every practice image (5–8% smaller).

## Run it

```sh
node main.ts            # reads /input/<id>/image.png, writes /output/<id>/image.png
```

`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the input and output
roots (used by the kit scorer). No dependencies, no network, no writes
outside `/output`.
