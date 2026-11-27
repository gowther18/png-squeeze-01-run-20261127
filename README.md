# png-squeeze-01-run-20261127

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

make.fun bounty entry: squeeze 1280x720 screenshots into the smallest PNG.

`main.ts` (Node 22, no dependencies) reads `/input/<id>/image.png` and writes
`/output/<id>/image.png` for the 8 instances:

- **Own PNG decoder** — chunks, zlib inflate, all five unfilter types; decodes to RGBA.
- **Form space** — palette (by count, by luminance, with tRNS), grey (ct 0 / ct 4),
  RGB (ct 2 / ct 6), each with the matching tRNS-key form when the image has a
  single fully-transparent colour. A palette image is not also tried as RGB/RGBA.
- **Filter screen** — per form, candidates fixed 0–4, `minsum` (PNG spec 12.8),
  `pairs` (fewest distinct neighbouring byte pairs), and `brute` (per row, all five
  filters, trial-compressed with zlib level 4 over the preceding 32 KiB). Each
  candidate is weighed by zlib level 6 bytes plus PLTE/tRNS overhead; smallest wins.
- **Own optimal-parse deflate** — LZ77 hash chains (cap 1024, good-enough exit at
  32, single-byte prune so deep walks stay cheap), shortest-path DP over the
  stream with iterated Huffman lengths (greedy seed, then one rebuild), 256 KiB
  blocks, dynamic Huffman, length-limited via package-merge. The whole stream is
  compared against zlib level 9 and the smaller one is emitted.
- **Own PNG writer** — CRC-32, chunks IHDR/PLTE/tRNS/IDAT/IEND only, bit depth 8.

Deterministic: no wall clock, no environment (other than the input/output dirs),
no files outside `/bot`, `/input`, `/output`, `/tmp`. Two runs produce
byte-identical outputs.

Local practice-set result (kit scorer): **720,557** (house baseline 420,399;
screen + brute + zlib 9 is 705,200). Per instance: i001 722, i002 706, i003 718,
i004 731, i005 742, i006 720, i007 701, i008 724 (points of 1000). Local runtime
~38 s for the set (sandbox limit 60 s).

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT (see LICENSE).
