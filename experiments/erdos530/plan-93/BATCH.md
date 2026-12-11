# Batch interval records for Erdős #530 (93/100 plan, G1c′)

`batch.py` generates the edge-shift records (n, i, lo, hi, cuts) for any chosen set of lengths. `batch_verify.py` checks them independently in Python. Lean also checks the complete length-288 certificate below. [Combined decoder](COMBINED.md) · [EdgeRows](../../../ErdosSwarm/Erdos530Gap93/Data.lean)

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
