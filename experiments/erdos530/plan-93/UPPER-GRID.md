# Edge rows from length 1024 to 1536

`ErdosSwarm.Erdos530Gap93.UpperGrid.lengthRows` proves `EdgeCenters.LengthRows n` for every multiple of eight from 1024 through 1536. For each admissible center and edge shift it supplies one real row satisfying the cost bound and each shoulder required at that center. This is the upper progression part of the 93/100 plan. [Lean theorem](../../../ErdosSwarm/Erdos530Gap93/UpperGrid.lean) · [Root-only fixture](CheckUpperGrid.lean)

## Certificate

At length `n = 1024 + 8k`, the centers run from `n − 768` through `n / 2`, inclusive. This gives `257 − 4k` centers for each `k = 0, …, 64`, and 8,385 in total. Each center has 655 physical shifts in `[0,327] ∪ [n−326,n]`, giving 5,492,175 center–shift pairs.

The same ten inclusive right endpoints partition the ordered shift indices at every center.

```text
48 71 95 130 468 544 571 595 625 654
```

The first interval starts at index zero. Each subsequent interval starts one past the previous endpoint. The interval from index 131 through 468 crosses the gap between the two ranges of physical shifts. At length 1024 it covers shifts 131–327 and 698–838. The 37-byte endpoint file expands to 83,850 intervals. [Endpoint file](upper-grid-ends.txt) · [Offline generator](upper_grid.py)

The generator searches eight probe centers with an integer headroom of 25,000,000,000. Lean then checks the actual cost and cuts separately at every center. The proof applies `BoundaryReplay.rows_of_checkEnds` with the shared `ReplayTables` decoder and row. Each kernel reduction handles one center. The 34 generated modules form two chains so that a build can run two replays concurrently. [Checker and proof macros](../../../ErdosSwarm/Erdos530Gap93/UpperGrid/Check.lean) · [Module generator](upper_grid_shards.py)

## Independent arithmetic

The Python verifier enumerates the expected arm pairs separately from the generator. For each center it checks the prescribed cuts and expands each interval into physical shifts. It compares the clipped row against the full maximum over those shifts. It then evaluates all twelve decoder iterations and all five final tents by direct integer dot products, and compares every cost with the generator's implementation. The integer bounds checked by `combined.check_bounds` keep the dot products and the final sum within signed 64-bit arithmetic. A full-maximum row can be reused at the same length, interval and clipped source depth. Placement on the host and the cost evaluation are repeated for every center. The tightest cost at each of the 65 lengths is also checked with the unbounded Python-integer scalar oracle. [Verifier](upper_grid_verify.py) · [Scalar oracle](combined_replay.py)

The smallest slack is **93,060,360,751**. It occurs at length 1536, center 768, on indices 131–468. The cost is 1,813,094,041,538,082 with cuts at 1152 and 384. At length 1024, center 256, removing endpoint 48 leaves the partition complete but merges indices 0–71. Its cost is 1,203,141,167,102,521 against a limit of 1,182,067,427,555,409. The root-only fixture checks that the partition still passes and that the kernel rejects the merged cost. [Fixture](CheckUpperGrid.lean)

## Replay times

Lake rebuilt all 34 replay modules and the exported theorem in **1,761.50 seconds** (29 minutes 21.5 seconds) on a machine with two available CPUs and the shared checker dependencies already built. The two chains ran concurrently. The numbers below are Lake's elapsed seconds per module, including overlap with the independent Python verifier. The slowest module took 217 seconds. The final assembly took 2.3 seconds.

| Lengths | Seconds | Lengths | Seconds |
|---|---:|---|---:|
| 1024 | 52 | 1160 | 92 |
| 1032 | 52 | 1168 | 88 |
| 1040 | 50 | 1176 | 88 |
| 1048 | 67 | 1184–1192 | 94 |
| 1056 | 108 | 1200–1208 | 87 |
| 1064 | 110 | 1216–1224 | 117 |
| 1072 | 70 | 1232–1240 | 158 |
| 1080 | 48 | 1248–1256 | 152 |
| 1088 | 48 | 1264–1272 | 146 |
| 1096 | 47 | 1280–1288 | 149 |
| 1104 | 47 | 1296–1304 | 134 |
| 1112 | 80 | 1312–1320 | 68 |
| 1120 | 99 | 1328–1344 | 91 |
| 1128 | 96 | 1352–1368 | 106 |
| 1136 | 93 | 1376–1400 | 217 |
| 1144 | 90 | 1408–1440 | 123 |
| 1152 | 92 | 1448–1536 | 106 |

The complete Python arithmetic and coverage check took **989.57 seconds** with one Python process. All 83,850 direct dot-product costs agreed with the generator.

## Reproduction

Run from the repository root with Python 3 and NumPy.

```bash
dir=experiments/erdos530/plan-93
out=$(mktemp -d)
python3 -B "$dir/upper_grid.py" endpoints > "$out/ends.txt"
cmp "$out/ends.txt" "$dir/upper-grid-ends.txt"
python3 -B "$dir/upper_grid.py" records > "$out/records.txt"
python3 -B "$dir/upper_grid_verify.py" "$out/records.txt"
python3 -B "$dir/upper_grid_shards.py" "$out/modules"
diff -rq --exclude=Check.lean "$out/modules" ErdosSwarm/Erdos530Gap93/UpperGrid
scripts/check.sh
lake env lean -DwarningAsError=true ErdosSwarm/Erdos530Gap93/UpperGrid/Check.lean
lake env lean -DwarningAsError=true ErdosSwarm/Erdos530Gap93/UpperGrid.lean
lake env lean -DwarningAsError=true experiments/erdos530/plan-93/CheckUpperGrid.lean
```

The SHA-256 hashes are `1325bd245d80ecf4231cbc8021a3b49bbdceb17d0d8cc238c6625ca2dab70392` for the endpoints and `1948ebd3cf4052897dcc6973d69f8819b43500766da5021ac57b9afa1bdc2c0f` for the expanded records.

For context, Phal and Gemini give the strict upper coefficient for the underlying Sidon problem. Bailleul and Riblet prove the lower coefficient `1/(3√3)`. The October 2026 sidon-palomar report is the earliest proof of `2/(3√3)` in the available references, followed by Park’s independent proof. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
