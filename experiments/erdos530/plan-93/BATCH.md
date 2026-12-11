# Batch interval records for Erdős #530 (93/100 plan, G1c′)

`batch.py` generates the edge-shift records (n, i, lo, hi, cuts) for any chosen set of lengths. `batch_verify.py` checks them independently in Python. Lean checks every center with right arm 768 and the complete length-288 certificate below. [Combined decoder](COMBINED.md) · [EdgeRows](../../../ErdosSwarm/Erdos530Gap93/Data.lean)

## Centers, cuts and intervals

A length n gets every center i = a with n = a + b, a ≤ b ≤ 768, 288 ≤ n, and 8 | n or b = 768. These are the conditions of `EdgeRows`. Its two Shoulder clauses give the cuts: i + 384 when b = 768, then i − 384 when a = 768. So (769, 1) is the off-stride center with cuts [385], and (1536, 768) has cuts [1152, 384]. Across the whole grid there are 35,173 centers on 829 lengths and 21,287,095 (center, edge shift) pairs.

For each center the records partition the shift-list indices 0, …, nshifts(n) − 1. These are the shifts s ≤ 327 or s > n − 327, as in `combined_replay.edge_shifts`. Each record must pass `combined.fast_cost` (the combined decoder, cut resets and the cost with the five final tents) against `combined.limit(n)`. From the first uncovered index, a binary search picks the right endpoint. Every chosen interval was evaluated and passed, so the cover does not depend on the cost being monotone. The longest passing interval is not guaranteed. On all four samples of COMBINED.md the binary search reproduces the greedy records of `combined-specs.txt` byte for byte.

The verifier doesn't reuse the generator's center enumeration or its search.
1. It loops over all arm pairs a ≤ b ≤ 768 to get the expected centers and cuts. The file must list exactly those centers, as consecutive blocks in increasing (n, i). Each cut must be ≥ 384 from i, and its reset window must lie inside [0, n].
2. Intervals must be consecutive from index 0 to the last index. Their physical segments must expand to exactly their slice of the edge-shift list.
3. Each row is the full-maximum oracle `sample.local_row`, which equals the clipped lookup `sample_lookup.assemble_py`. Its `fast_cost` must be ≤ the limit. The Python-integer scalar replay `combined_replay.scalar_cost` must match on the least-slack record of each center and on every K-th record (`--scalar-every K`, default 50).

`--self-test` rejects five mutations: a removed interval, a wrong cut, a missing center, an overlapping interval, and a merged interval whose cost exceeds the limit.

## Measurements

These were measured on one thread of an AMD EPYC 7R13 with Python 3.12.3 and NumPy 1.26.4. Slack is the integer limit minus the cost, minimized over all records. Wall times vary with machine load. For n = 768 the table gives two runs.

| Run | Centers | Shifts per center | Records | Two-segment records | Cost evaluations | Least slack | Generate | Verify |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| n = 288, i = 0..144 | 145 | 289 | 1,885 | 0 | 15,213 | 233,116,819 at i = 35 | 19.1 s | 35.5 s, all scalar |
| (769, 1), cuts [385] | 1 | 655 | 28 | 1 | 205 | 1,296,384,409 | 0.3 s | 1.7 s for both centers, all scalar |
| (1536, 768), cuts [1152, 384] | 1 | 655 | 10 | 1 | 87 | 878,582,776 | 0.2 s |  |
| n = 768, i = 0..384, not committed | 385 | 655 | 3,863 | 385 | 33,510 | 18,237,868 at i = 213 | 54.9 s, 86.8 s | 71.1 s, 59.0 s, 458 scalar |

At n = 288 each center needs 10 to 46 records. At n = 768 it needs 8 to 36, and the center i = 0 (cut 384) has the 36 records of COMBINED.md. At about 0.14 s per center, as at n = 768, one thread would take roughly 1.4 hours to generate the whole grid. This is an estimate and was not run.

Committed output, in the n:i:lo:hi[:cut,…] format of `combined-specs.txt`:

| File | Records | SHA-256 |
|:---|---:|:---|
| [batch-288-specs.txt](batch-288-specs.txt) | 1,885 | `32a7858665990a9925b48be1332bf6da6afa726f0a0c0a916dde08f4695d663d` |
| [batch-boundary-specs.txt](batch-boundary-specs.txt) | 38 | `caa7afec3649238a4ba998ac82068877a84edc05d785189f3080d9654e8bce94` |
| n = 768, regenerated only | 3,863 | `ea2cdc8b6e1101dc35e071ba00ec9b03df3d941c262c96b0b064767f141328c1` |

## Reproduction

Run these commands from the repository root in Bash, with Python 3 and NumPy. The four-center fixture of COMBINED.md is unchanged, and its own commands still reproduce `combined-specs.txt`.

```bash
dir=experiments/erdos530/plan-93
out=$(mktemp -d)
python3 -B "$dir/batch.py" "$out/288.txt" --length 288 --summary "$out/288.tsv"
cmp "$dir/batch-288-specs.txt" "$out/288.txt"
python3 -B "$dir/batch.py" "$out/boundary.txt" --center 769:1 --center 1536:768
cmp "$dir/batch-boundary-specs.txt" "$out/boundary.txt"
python3 -B "$dir/batch_verify.py" "$out/288.txt" --length 288 --scalar-every 1 --self-test
python3 -B "$dir/batch_verify.py" "$out/boundary.txt" --center 769:1 --center 1536:768 --scalar-every 1 --self-test
python3 -B "$dir/batch.py" "$out/768.txt" --length 768 && sha256sum "$out/768.txt"
python3 -B "$dir/batch_verify.py" "$out/768.txt" --length 768
python3 -B "$dir/batch.py" "$out/four.txt" --center 288:0 --center 768:0 --center 1000:500 --center 1536:768
cmp "$dir/combined-specs.txt" "$out/four.txt"
python3 -B "$dir/combined.py" "$out/intervals.txt" && cmp "$dir/combined-specs.txt" "$out/intervals.txt"
```

## Lean replay for right arm 768

For each left arm `a` from 0 through 768, `CappedReplay.capped_centerRows` gives a real row for every edge shift at length `a + 768`. The same row satisfies the shoulder at `a + 384` and, when `a = 768`, the shoulder at 384. At a length `n` with `¬ 8 ∣ n`, each admissible center has right arm 768. The corollary `CappedReplay.lengthRows_of_not_dvd` therefore supplies `EdgeCenters.LengthRows n` for all such lengths. [Lean theorems](../../../ErdosSwarm/Erdos530Gap93/CappedReplay.lean)

The 769 capped centers comprise 672 off-stride lengths and 97 on-stride centers. Each has 655 edge shifts. The kernel checks 7,710 intervals covering all 503,695 center–shift pairs. The fixture reconstructs the prior boundary records at lengths 769 and 1536 and checks the least slack found by the independent scalar replay. It is 2,447,295 at length 1356, center 588, on indices 137 through 491 with cut 972. The scalar replay checked all 7,710 costs in 878.2 seconds. [Root-import fixture](CheckCappedReplay.lean) · [Endpoint generator](capped.py)

The endpoint module occupies 41,364 bytes and has SHA-256 `7de75c6cfdff7006c2781a6bfc8cd735a16fc36c8f6b119e1667bbd148b018c9`. Six successive Lean modules check 128 centers apiece, one center per kernel reduction. The public theorem checks the last center at `a = 768`. Across two repository builds with the decoder tables cached and `LEAN_NUM_THREADS=1`, Lake reported 193, 60, 55, 55, 89 and 157 seconds for the six prefixes and 11 seconds for the public module. The seven module times total 620 seconds on this shared machine with Lean 4.33.1.

Regenerate the endpoint module and compare it with the committed bytes from the repository root.

```bash
out=$(mktemp)
python3 -B experiments/erdos530/plan-93/capped.py "$out"
cmp "$out" ErdosSwarm/Erdos530Gap93/CappedData.lean
scripts/check.sh
lake env lean -j1 -DwarningAsError=true experiments/erdos530/plan-93/CheckCappedReplay.lean
```

## Lean replay at length 288

`ErdosSwarm.Erdos530Gap93.Length288.rows` proves that for all `i` and `s` with `2 * i ≤ 288` and `s ≤ 288`, there is a real charge row `c` satisfying `RowOK 288 i s c`. At this length all 289 shifts are edge shifts and neither arm needs a cut. The proof covers 41,905 center–shift pairs. Its corollary `Length288.lengthRows` supplies `EdgeCenters.LengthRows 288` to the assembly over all lengths. [Lean theorems](../../../ErdosSwarm/Erdos530Gap93/Length288.lean)

Lean reads the 145 endpoint lists directly from the committed file. For each center, `BoundaryReplay.checkEnds` reconstructs the intervals and checks their partition and costs using the shared lookup and decoder tables. The kernel checks 1,885 cost comparisons in total. The fixture expands the endpoint lists back to all four fields of every record and compares the resulting text byte for byte. [Endpoint checker](../../../ErdosSwarm/Erdos530Gap93/BoundaryReplay.lean) · [Root-import fixture](CheckLength288.lean) · [Batch records](batch-288-specs.txt)

The scalar replay found the smallest slack on interval 42 through 110 at center 35. The kernel verifies its value there, 233,116,819. Deleting the first endpoint at center 0 keeps a complete partition and merges its first two intervals. The kernel checks that the merged cost is 279,246,803,592,618, above the limit of 274,832,895,686,737. [Cost and mutation checks](CheckLength288.lean)

With the dependency modules built, a single-threaded strict run of the length-288 module took 20.49 seconds and peaked at 3.22 GiB on Lean 4.33.1. Five blocks of 29 centers keep the reductions bounded. Each center gets its own kernel check. Run from the repository root.

```bash
scripts/check.sh
/usr/bin/time -f 'wall_s %e peak_KiB %M' lake env lean -j1 -DwarningAsError=true ErdosSwarm/Erdos530Gap93/Length288.lean
lake env lean -DwarningAsError=true experiments/erdos530/plan-93/CheckLength288.lean
```

## Lean replay at the lengths 296 through 640

`ErdosSwarm.Erdos530Gap93.ShortLengths.lengthRows` proves `EdgeCenters.LengthRows n` for every multiple of eight n with 296 ≤ n ≤ 640. At these 44 lengths n ≤ 654, so every shift 0, …, n is an edge shift and no center has a cut. Length n has n/2 + 1 centers and n + 1 physical shifts per center. Over the 44 lengths that is 10,340 centers and 5,076,500 center–shift pairs, covered by 105,526 intervals. [Assembly](../../../ErdosSwarm/Erdos530Gap93/ShortLengths.lean) · [Shared checker](../../../ErdosSwarm/Erdos530Gap93/ShortLengths/Common.lean) · [Root-import fixture](CheckShortLengths.lean)

The intervals are batch.py's records, stored compactly. `short-ends/<n>.txt` has one line `i:e1,…,ek` per center, listing the inclusive right endpoints; each interval starts one past the previous endpoint. `short_lengths.py ends` writes these files from batch.py output and rejects anything that is not a consecutive partition of 0..n at every center. `short_lengths.py expand` turns them back into batch.py's records byte for byte. `short_lengths.py lean` writes the 44 modules `ShortLengths/L<n>.lean` and the assembly. Each module reads its file with `include_str`. The kernel then runs `BoundaryReplay.checkEnds` with the cached lookup and decoder of `ReplayTables`, one proof per center, in blocks of 16 centers. The hand-written `ShortLengths.Common` turns the passing checks into `CenterRows` through `BoundaryReplay.rows_of_checkEnds`. The 44 files total 508 KB; `cat` of them in increasing n has SHA-256 `134075e9c4076110ac9d72dd07d2524ec327356eea65913b4cf8203c0e414c55`.

`batch_verify.py --length n` accepted the expanded records of all 44 lengths, 105,526 records, 12,266 of them also through the scalar replay. The least slack over all 105,526 intervals is 1,351,988, at n = 480, center 129, on shifts 271 through 379. The fixture checks that value in the kernel. It also deletes the first endpoint of center 0 at n = 640: the partition stays complete, but the merged interval 0..484 costs more than the limit and `checkCenter` rejects it. [Cost and mutation checks](CheckShortLengths.lean)

Measurements on Lean 4.33.1 and the machine above, 4 cores shared with other jobs. Generate is batch.py's own timer. Four lengths ran at a time at host load 15 to 45, so these times are well above one idle thread. Verify is the wall time of `batch_verify.py --length n`, one length at a time, at load 8 to 20. Lean module is lake's time for `lake build ErdosSwarm.Erdos530Gap93.ShortLengths.L<n>` with its dependencies built, and the peak RSS of `lean`. Lengths 296–400 were built one at a time at load about 23, and lengths 408–640 two at a time at load 8 to 17.

| n | Centers | Shifts per center | Center–shift pairs | Intervals | Cost evaluations | Least slack | Generate | Verify | Lean module |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 296 | 149 | 297 | 44,253 | 1,829 | 14,801 | 262,966,976 at i = 31 | 46.7 s | 52.28 s | 144 s, 3.40 GiB |
| 304 | 153 | 305 | 46,665 | 1,803 | 14,540 | 78,211,360 at i = 92 | 44.3 s | 57.15 s | 134 s, 3.36 GiB |
| 312 | 157 | 313 | 49,141 | 1,786 | 14,427 | 56,379,057 at i = 15 | 45.8 s | 59.37 s | 147 s, 3.39 GiB |
| 320 | 161 | 321 | 51,681 | 1,791 | 14,550 | 205,304,670 at i = 86 | 52.7 s | 58.35 s | 176 s, 3.43 GiB |
| 328 | 165 | 329 | 54,285 | 1,813 | 14,711 | 209,718,785 at i = 116 | 78.6 s | 57.37 s | 156 s, 3.43 GiB |
| 336 | 169 | 337 | 56,953 | 1,834 | 14,924 | 43,202,528 at i = 140 | 83.0 s | 62.78 s | 74 s, 3.45 GiB |
| 344 | 173 | 345 | 59,685 | 1,851 | 15,001 | 146,141,460 at i = 140 | 83.6 s | 67.09 s | 50 s, 3.46 GiB |
| 352 | 177 | 353 | 62,481 | 1,854 | 15,133 | 699,982,069 at i = 16 | 85.0 s | 68.94 s | 30 s, 3.50 GiB |
| 360 | 181 | 361 | 65,341 | 1,880 | 15,315 | 87,448,170 at i = 169 | 88.1 s | 72.51 s | 43 s, 3.53 GiB |
| 368 | 185 | 369 | 68,265 | 1,911 | 15,628 | 144,330,341 at i = 75 | 88.5 s | 72.85 s | 110 s, 3.54 GiB |
| 376 | 189 | 377 | 71,253 | 1,942 | 15,892 | 212,374,306 at i = 120 | 90.9 s | 75.44 s | 117 s, 3.48 GiB |
| 384 | 193 | 385 | 74,305 | 1,979 | 16,240 | 182,174,073 at i = 45 | 95.4 s | 100.66 s | 74 s, 3.60 GiB |
| 392 | 197 | 393 | 77,421 | 2,014 | 16,592 | 71,729,234 at i = 22 | 909.2 s | 102.48 s | 82 s, 3.60 GiB |
| 400 | 201 | 401 | 80,601 | 2,051 | 16,876 | 30,129,559 at i = 38 | 907.5 s | 100.73 s | 70 s, 3.62 GiB |
| 408 | 205 | 409 | 83,845 | 2,088 | 17,157 | 149,930,705 at i = 199 | 904.9 s | 101.25 s | 113 s, 3.49 GiB |
| 416 | 209 | 417 | 87,153 | 2,122 | 17,449 | 57,480,202 at i = 123 | 899.0 s | 55.76 s | 113 s, 3.57 GiB |
| 424 | 213 | 425 | 90,525 | 2,154 | 17,781 | 163,182,356 at i = 8 | 48.5 s | 49.76 s | 94 s, 3.47 GiB |
| 432 | 217 | 433 | 93,961 | 2,191 | 18,127 | 37,101,514 at i = 56 | 48.2 s | 34.92 s | 96 s, 3.45 GiB |
| 440 | 221 | 441 | 97,461 | 2,228 | 18,439 | 221,221,520 at i = 61 | 50.1 s | 18.55 s | 119 s, 3.54 GiB |
| 448 | 225 | 449 | 101,025 | 2,262 | 18,804 | 213,921,385 at i = 23 | 51.9 s | 29.57 s | 117 s, 3.54 GiB |
| 456 | 229 | 457 | 104,653 | 2,299 | 19,144 | 96,466,096 at i = 10 | 87.1 s | 33.73 s | 128 s, 3.54 GiB |
| 464 | 233 | 465 | 108,345 | 2,338 | 19,498 | 147,338,496 at i = 36 | 91.4 s | 74.08 s | 133 s, 3.55 GiB |
| 472 | 237 | 473 | 112,101 | 2,376 | 19,829 | 115,476,818 at i = 76 | 104.9 s | 83.11 s | 142 s, 3.48 GiB |
| 480 | 241 | 481 | 115,921 | 2,414 | 20,219 | 1,351,988 at i = 129 | 135.7 s | 86.98 s | 143 s, 3.56 GiB |
| 488 | 245 | 489 | 119,805 | 2,454 | 20,565 | 93,560,556 at i = 76 | 178.2 s | 59.08 s | 110 s, 3.64 GiB |
| 496 | 249 | 497 | 123,753 | 2,493 | 20,912 | 26,705,006 at i = 94 | 183.1 s | 61.26 s | 116 s, 3.64 GiB |
| 504 | 253 | 505 | 127,765 | 2,534 | 21,297 | 69,459,486 at i = 16 | 199.4 s | 73.92 s | 101 s, 3.73 GiB |
| 512 | 257 | 513 | 131,841 | 2,576 | 21,630 | 258,497,927 at i = 36 | 196.0 s | 51.08 s | 105 s, 3.78 GiB |
| 520 | 261 | 521 | 135,981 | 2,615 | 22,018 | 32,901,850 at i = 217 | 197.8 s | 46.11 s | 147 s, 3.91 GiB |
| 528 | 265 | 529 | 140,185 | 2,655 | 22,409 | 82,558,287 at i = 115 | 211.7 s | 34.38 s | 147 s, 3.91 GiB |
| 536 | 269 | 537 | 144,453 | 2,695 | 22,869 | 15,254,669 at i = 258 | 216.8 s | 33.55 s | 122 s, 3.89 GiB |
| 544 | 273 | 545 | 148,785 | 2,735 | 23,184 | 14,763,850 at i = 115 | 210.7 s | 30.35 s | 131 s, 3.96 GiB |
| 552 | 277 | 553 | 153,181 | 2,775 | 23,579 | 403,249,426 at i = 115 | 222.3 s | 35.41 s | 144 s, 3.96 GiB |
| 560 | 281 | 561 | 157,641 | 2,815 | 23,900 | 466,453,313 at i = 242 | 223.1 s | 35.68 s | 172 s, 3.99 GiB |
| 568 | 285 | 569 | 162,165 | 2,855 | 24,289 | 7,044,339 at i = 173 | 233.2 s | 37.26 s | 160 s, 3.99 GiB |
| 576 | 289 | 577 | 166,753 | 2,895 | 24,660 | 9,176,223 at i = 178 | 236.9 s | 40.29 s | 144 s, 4.03 GiB |
| 584 | 293 | 585 | 171,405 | 2,937 | 25,015 | 209,558,934 at i = 266 | 271.2 s | 43.04 s | 110 s, 4.11 GiB |
| 592 | 297 | 593 | 176,121 | 2,977 | 25,374 | 20,292,878 at i = 24 | 290.6 s | 59.41 s | 118 s, 4.09 GiB |
| 600 | 301 | 601 | 180,901 | 3,017 | 25,778 | 65,430,200 at i = 219 | 304.0 s | 101.57 s | 169 s, 4.08 GiB |
| 608 | 305 | 609 | 185,745 | 3,057 | 26,106 | 139,797,630 at i = 301 | 306.4 s | 104.43 s | 179 s, 4.06 GiB |
| 616 | 309 | 617 | 190,653 | 3,097 | 26,500 | 208,111,477 at i = 88 | 202.6 s | 117.51 s | 165 s, 4.02 GiB |
| 624 | 313 | 625 | 195,625 | 3,138 | 26,883 | 21,647,737 at i = 261 | 208.3 s | 138.60 s | 167 s, 4.09 GiB |
| 632 | 317 | 633 | 200,661 | 3,178 | 27,377 | 40,599,525 at i = 259 | 209.6 s | 97.19 s | 163 s, 4.08 GiB |
| 640 | 321 | 641 | 205,761 | 3,218 | 27,834 | 97,188,776 at i = 258 | 204.9 s | 110.98 s | 159 s, 4.17 GiB |
| **296–640** | **10,340** | | **5,076,500** | **105,526** | **883,256** | **1,351,988 at n = 480, i = 129** | 160.5 min | 48.1 min | 90.6 min |

## Reproduction (lengths 296–640)

Regenerating all 44 lengths with batch.py takes about 2.7 CPU hours (column Generate). The other steps take minutes.

```bash
dir=experiments/erdos530/plan-93
out=$(mktemp -d)
for n in $(seq 296 8 640); do python3 -B "$dir/batch.py" "$out/$n.txt" --length $n --summary "$out/$n.tsv"; done
python3 -B "$dir/short_lengths.py" ends $(seq -f "$out/%g.txt" 296 8 640) --out "$out/ends"
diff -r "$dir/short-ends" "$out/ends"
python3 -B "$dir/short_lengths.py" lean --ends "$dir/short-ends" --out "$out/lean/ShortLengths"
for n in $(seq 296 8 640); do cmp "$out/lean/ShortLengths/L$n.lean" "ErdosSwarm/Erdos530Gap93/ShortLengths/L$n.lean"; done
cmp "$out/lean/ShortLengths.lean" ErdosSwarm/Erdos530Gap93/ShortLengths.lean
for n in $(seq 296 8 640); do
  python3 -B "$dir/short_lengths.py" expand "$dir/short-ends/$n.txt" > "$out/x$n.txt"
  cmp "$out/$n.txt" "$out/x$n.txt"
  python3 -B "$dir/batch_verify.py" "$out/x$n.txt" --length $n
done
scripts/check.sh
lake env lean -DwarningAsError=true experiments/erdos530/plan-93/CheckShortLengths.lean
```

## Lean replay at lengths 696 through 1016

`ErdosSwarm.Erdos530Gap93.LengthsMid.lengthRows` proves `EdgeCenters.LengthRows n` for every `n` with `696 ≤ n`, `n ≤ 1016` and `8 ∣ n`. These 41 lengths have 13,621 centers. Each center has all 655 edge shifts, so the proof covers 8,921,755 center–shift pairs. Every length has its own module `Mid/L<n>.lean`, and its theorem `Mid.L<n>.lengthRows` gives `LengthRows n` for that length. From 768 on, the first center `n − 768` has the right arm 768. Its rows carry the shoulder cut at `n − 768 + 384`, which `BoundaryReplay` takes from `EdgeCover.armCuts`. [Range theorem](../../../ErdosSwarm/Erdos530Gap93/LengthsMid.lean) · [Shared replay](../../../ErdosSwarm/Erdos530Gap93/MidReplay.lean) · [Root-import fixture](CheckMidLengths.lean)

[`mid-ends.txt`](mid-ends.txt) has one line `n:i:e₁,…,e_k` per center. It lists the inclusive right endpoints of the center's intervals over the edge-shift indices 0 through 654. There are 155,142 intervals, and the file's SHA-256 is `6d0393bf3928143314457e876c0c5e15c9171308f55046d3660cc77be4ecdc3b`. Lean reads the file with `include_str`. For each center, `BoundaryReplay.checkEnds` rebuilds the intervals and checks the partition and every cost against the limit. The kernel checks each center in its own reduction.

[`mid_gen.py`](mid_gen.py) writes the endpoint lists. Within a length it walks the centers in increasing `i` and starts each one from the previous center's endpoints. The first center starts from the partition P = [48, 71, 95, 130, 468, 544, 571, 595, 625, 654]. At each uncovered index the generator tries the next candidate endpoint and merges forward through later candidates while the interval passes. If the candidate fails, it binary-searches below it. Every emitted interval was evaluated and passed `combined.fast_cost ≤ combined.limit(n)`. At 1016 every center passes with P alone. At 696 and 768 some centers need up to 43 and 45 intervals. The generator's least slack is 7,427,598, at center 148 of length 840. All 41 lengths took about 8 minutes with four processes.

[`mid_to_batch.py`](mid_to_batch.py) expands the lists of one length into the record format `n:i:lo:hi[:cut]` above, and `batch_verify.py` checked each length's file with `--length n`. All 41 runs returned 0. They covered the expected centers and cuts and all 655 shifts per center. The verifier recomputed every cost and cross-checked records with the scalar replay. The 41 runs took about 2 CPU hours, four at a time.

Each row gives the `batch_verify.py` figures: the centers and the capped center's cut, the intervals, the least slack `limit − cost` and the verifier's time in seconds.

| n | centers i | cut | centers | intervals | least slack | verify s |
|---:|:---|---:|---:|---:|---:|---:|
| 696 | 0–348 | — | 349 | 4,480 | 393,167,239 | 214 |
| 704 | 0–352 | — | 353 | 4,529 | 139,740,438 | 238 |
| 712 | 0–356 | — | 357 | 4,521 | 186,595,245 | 240 |
| 720 | 0–360 | — | 361 | 4,571 | 13,139,766 | 159 |
| 728 | 0–364 | — | 365 | 4,620 | 93,442,239 | 161 |
| 736 | 0–368 | — | 369 | 4,522 | 42,950,029 | 219 |
| 744 | 0–372 | — | 373 | 4,717 | 139,881,038 | 208 |
| 752 | 0–376 | — | 377 | 4,766 | 141,649,819 | 196 |
| 760 | 0–380 | — | 381 | 4,649 | 75,329,469 | 179 |
| 768 | 0–384 | 384 | 385 | 4,695 | 301,332,239 | 224 |
| 776 | 8–388 | 392 | 381 | 4,432 | 202,021,220 | 157 |
| 784 | 16–392 | 400 | 377 | 4,708 | 794,054,449 | 177 |
| 792 | 24–396 | 408 | 373 | 4,148 | 2,117,209,618 | 169 |
| 800 | 32–400 | 416 | 369 | 4,682 | 1,190,542,204 | 193 |
| 808 | 40–404 | 424 | 365 | 4,369 | 189,527,094 | 181 |
| 816 | 48–408 | 432 | 361 | 4,611 | 1,786,816,386 | 193 |
| 824 | 56–412 | 440 | 357 | 4,440 | 239,051,742 | 208 |
| 832 | 64–416 | 448 | 353 | 4,403 | 287,448,544 | 210 |
| 840 | 72–420 | 456 | 349 | 4,171 | 7,427,598 | 205 |
| 848 | 80–424 | 464 | 345 | 4,265 | 784,288,111 | 198 |
| 856 | 88–428 | 472 | 341 | 4,289 | 1,408,310,086 | 184 |
| 864 | 96–432 | 480 | 337 | 3,475 | 1,510,720,446 | 161 |
| 872 | 104–436 | 488 | 333 | 3,925 | 1,044,145,744 | 165 |
| 880 | 112–440 | 496 | 329 | 3,316 | 2,305,152,270 | 151 |
| 888 | 120–444 | 504 | 325 | 3,250 | 240,425,060 | 142 |
| 896 | 128–448 | 512 | 321 | 3,210 | 922,846,779 | 144 |
| 904 | 136–452 | 520 | 317 | 3,187 | 2,529,685,868 | 142 |
| 912 | 144–456 | 528 | 313 | 3,139 | 1,546,877,360 | 141 |
| 920 | 152–460 | 536 | 309 | 3,091 | 242,073,421 | 140 |
| 928 | 160–464 | 544 | 305 | 3,050 | 1,555,941,350 | 134 |
| 936 | 168–468 | 552 | 301 | 3,010 | 694,945,246 | 133 |
| 944 | 176–472 | 560 | 297 | 2,970 | 23,532,564,990 | 135 |
| 952 | 184–476 | 568 | 293 | 2,930 | 25,503,291,713 | 109 |
| 960 | 192–480 | 576 | 289 | 2,890 | 24,038,818,475 | 113 |
| 968 | 200–484 | 584 | 285 | 2,850 | 11,082,971,283 | 108 |
| 976 | 208–488 | 592 | 281 | 2,810 | 16,353,513,406 | 111 |
| 984 | 216–492 | 600 | 277 | 2,771 | 6,739,424,746 | 129 |
| 992 | 224–496 | 608 | 273 | 2,730 | 13,755,403,243 | 128 |
| 1000 | 232–500 | 616 | 269 | 2,690 | 13,412,362,631 | 133 |
| 1008 | 240–504 | 624 | 265 | 2,650 | 69,304,028,497 | 118 |
| 1016 | 248–508 | 632 | 261 | 2,610 | 10,615,465,273 | 158 |
| **all** | | | **13,621** | **155,142** | **7,427,598** (n = 840) | |

The Lean modules check 25 centers per block, one `decide +kernel` per center. A first version that reduced a whole block at once peaked at 21.6 GB at length 1016. With the dependency modules built, a single-threaded strict run of length 768 (4,695 intervals) took 104.9 s of user time and peaked at 4.24 GiB on Lean 4.33.1. A default run of length 1016 (2,610 intervals) took 56.3 s and peaked at 3.64 GiB. The host was shared, with load about 15, so the wall times were 306 s and 125 s. One `lake build` of 18 of the modules (80,470 intervals) used 1,647 s of user time, about 20 ms per interval. That puts the whole range at about 53 CPU minutes. With four jobs, `lake` reported between 132 and 261 s per module.

```bash
dir=experiments/erdos530/plan-93
out=$(mktemp -d)
python3 -B "$dir/mid_gen.py" "$dir" "$out/gen"
for n in $(seq 696 8 1016); do cat "$out/gen/$n.txt"; done | cut -d: -f1-3 | cmp - "$dir/mid-ends.txt"
seq 696 8 1016 | xargs -P 4 -I{} sh -c 'python3 -B "$0/mid_to_batch.py" "$0/mid-ends.txt" "$1/{}.txt" --length {} &&
  python3 -B "$0/batch_verify.py" "$1/{}.txt" --length {} > "$1/{}.log" || echo "FAIL {}"' "$dir" "$out"
python3 -B "$dir/mid_mkmod.py" 768 | diff - ErdosSwarm/Erdos530Gap93/Mid/L768.lean
/usr/bin/time -f 'wall_s %e peak_KiB %M' lake env lean -j1 -DwarningAsError=true ErdosSwarm/Erdos530Gap93/Mid/L768.lean
lake env lean -DwarningAsError=true "$dir/CheckMidLengths.lean"
```
