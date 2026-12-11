# Edge rows at the six progression lengths 648 through 688

`ErdosSwarm/Erdos530Gap93/ProgressionRows.lean` proves `lengthRows_648_688`: `LengthRows n` for
every `648 ≤ n ≤ 688` with `8 ∣ n`. The kernel checks the endpoint lists of
[batch-progression-specs.txt](batch-progression-specs.txt) with `BoundaryReplay.checkEnds`.
The fixture is [CheckProgressionRows.lean](CheckProgressionRows.lean).

At 648 the edge shifts cover all of `0, …, 648`. At 656 and above the shifts 328 and 329 are not
edge shifts, so some intervals at these lengths split into two physical segments.

## Counts

All records were produced by `batch.py` and accepted by `batch_verify.py` (default scalar replay,
every 50th record), one length per run. Generation and verification ran on one thread of a
shared 4-core host. The generator sorts by (n, i), so one run over all six lengths writes the
six per-length files concatenated in order.

| n | Centers | Shifts per center | Records | Two-segment records | Least slack | Generate | Verify |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 648 | 325 | 649 | 3,259 | 0 | 77,825,798 at i = 106 | 113.3 s | 154.5 s |
| 656 | 329 | 655 | 3,299 | 329 | 131,426,313 at i = 239 | 125.7 s | 161.4 s |
| 664 | 333 | 655 | 3,339 | 333 | 5,320,235 at i = 274 | 126.0 s | 172.5 s |
| 672 | 337 | 655 | 3,379 | 337 | 5,169,530 at i = 94 | 119.8 s | 166.4 s |
| 680 | 341 | 655 | 3,421 | 341 | 96,869,294 at i = 178 | 118.6 s | 169.2 s |
| 688 | 345 | 655 | 3,461 | 345 | 39,420,547 at i = 163 | 114.7 s | 165.5 s |

In all: 2,010 centers and 20,158 records. The SHA-256 of `batch-progression-specs.txt` is
`b3c20eeb68730589a4ced04106f6d3d8dba2b0b10a74c16e47aa223d417f9592`.

## Kernel replay

`progression_emit.py` writes `ProgressionRows/Ends<n>/Part<m>.lean`, 45 modules in all. Each
holds 48 centers, checked by `decide +kernel` in groups of 8. `Ends<n>.lean` assembles the
parts. A single `decide +kernel` for a whole length did not finish in 20 minutes.

`lake build ErdosSwarm.Erdos530Gap93.ProgressionRows` ran on 4 shared cores at load 22 to 45.
It took 1,011 s user CPU, 22 minutes wall and 6.9 GB peak memory. The `Part0` modules, centers
0 to 47 with the longest crossing covers, took 330 to 420 s each. The other parts took 43 to
88 s each.

## Reproduction

```bash
dir=experiments/erdos530/plan-93
out=$(mktemp -d)
python3 -B "$dir/batch.py" "$out/specs.txt" --length 648 --length 656 --length 664 \
  --length 672 --length 680 --length 688
cmp "$dir/batch-progression-specs.txt" "$out/specs.txt"
python3 -B "$dir/batch_verify.py" "$out/specs.txt" --length 648 --length 656 --length 664 \
  --length 672 --length 680 --length 688
mkdir "$out/lean"
python3 -B "$dir/progression_emit.py" "$out/specs.txt" "$out/lean"
diff -r ErdosSwarm/Erdos530Gap93/ProgressionRows "$out/lean" -x Basic.lean
```
