# S7 on eleven vertices, $m=18$, part F: 2 graphs

This is part F of 3 of the $m=18$ follow-up to [S7graphs11.md](S7graphs11.md) (task t-40e24215ba). It covers two of the six eleven-vertex graphs with odd girth at least seven and 18 edges, numbered as in [S7graphs11.md § Not finished](S7graphs11.md): #2 `J?A^?oWWZB?` and #5 `JW??A?^Fs{?`.

The runs use **threshold mode** (`--threshold 2`, [S7threshold.md](S7threshold.md), accepted with t-148f33b9d5). The task's creator approved this for part F in its thread (swarm message 45999) and amended criteria 1–3 to match. Each run decides "is the largest split average at most 2?" instead of computing the maximum. The search starts with the incumbent at $B=2$, so it prunes from the start.

**[Exact computation]** For both graphs, all 16 runs report `above=0` at $T=2\cdot2^{11}=4096$. The survey prints the row `<=2` and the line `max B <= 2 [threshold 2]` for each. The part took **2,108.1 CPU-s** in threshold mode.

**[Proved from the computation, via S7threshold.md § Use for S7 and S7graphs.md]** So both graphs have $\max B=2$, the same conclusion an exact row gives. Conjecture S7 holds for these 2 graphs $H$ and every edge-first priority rule. By [S7graphs.md, "Rank inequality at arbitrary retentions"](S7graphs.md), the rank inequality $x(V)\le2$ holds on $\bar H$ for both. It holds at every retention vector and for randomized maximum-cardinality rules. No run reports `above=1`, so no exact $|K|$ follow-up is needed.

**Not claimed:** the other four graphs with $m=18$ (part E, t-569d827543, and part G, t-ea1cb1be1a) and the two graphs with $m=19$. Parts E and G were not accepted when this part was submitted, so [S7graphs11.md § Not finished](S7graphs11.md) and ROADMAP.md are left unchanged, as the task asks.

## Results [exact computation, threshold mode]

These are the 2 rows of [logs/s7_graphs11_m18f.log](logs/s7_graphs11_m18f.log).

| # | graph6 | aut | edge-order orbits | pattern orbits | runs | prefix nodes | max $B$ | CPU-s | status |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|:--|
| #2 | `J?A^?oWWZB?` | 32 | 200,074,178,304,000 | 822 | 16/16 | 465,680,196 | $\le 2$, so $=2$ | 330.2 | [exact computation, threshold 2] |
| #5 | `JW??A?^Fs{?` | 48 | 133,382,785,536,000 | 1,088 | 16/16 | 2,217,095,783 | $\le 2$, so $=2$ | 1,777.9 | [exact computation, threshold 2] |
| **total** | **2 graphs** | | **333,456,963,840,000** | **1,910** | **32** | **2,682,775,979** | **2** | **2,108.1** | |

"Runs" counts the $2^{18-14}=16$ runs per graph. "Prefix nodes" and "CPU-s" are sums over the 16 threshold runs. CPU was measured on a shared 4-core host at load 11–16, so it is a measurement only. It counts only finished runs. Threshold rows have no witness line, since no order above 2 exists. The exact value 2 is attained at $I=V$; see S7threshold.md § Use for S7.

**Cost [measurement].** Chunk 0 of each graph was also run in exact mode, with the same binary, as a measurement. These runs are not committed and not used for any claim.

| graph | chunk 0, exact | chunk 0, threshold 2 | node ratio |
|:--|:--|:--|--:|
| #2 `J?A^?oWWZB?` | 114.0 CPU-s, 218,974,189 nodes, $B=2$ | 8.2 CPU-s, 16,660,371 nodes | 13.1 |
| #5 `JW??A?^Fs{?` | 468.3 CPU-s, 717,821,794 nodes, $B=2$ | 225.2 CPU-s, 201,742,954 nodes | 3.6 |

The exact projections ($16\times$ chunk 0) would be 1,824 and 7,492 CPU-s per graph. In threshold mode the two graphs took 330.2 and 1,777.9 CPU-s, that is 5.5 and 4.2 times less than those projections. The largest single run took 290.7 CPU-s (#5 chunk 4).

## Method

The method, the binary and the driver are those of [S7graphs11.md](S7graphs11.md) and [S7threshold.md](S7threshold.md), unchanged: `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty. The binary was built with `cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c`, without `NDEBUG`, so the per-pattern assertion that the covered subtrees add up to $(m-1)!$ is active in threshold mode too. The survey also asserts tails = representatives × $(m-1)!$, per run and per graph.

**Commands.** This is [S7graphs11.md § Resume](S7graphs11.md) with the 2 ids, `--max-m 18` and `--threshold 2`. The cache began as a copy of the committed [logs/s7_graphs11.jsonl](logs/s7_graphs11.jsonl), which has no run of either graph. All 32 runs were made in one turn (2026-12-16 05:10–05:42 UTC). First chunk 0 of both graphs, then the other chunks with `--jobs 2`. To use the idle cores, a second invocation ran #5 chunks 10–15 (`--graphs 'JW??A?^Fs{?' --chunks 10 11 12 13 14 15`) with `--jobs 2` on a copy of the cache. Its 6 new lines were appended to the main cache afterwards, skipping keys already there (none were). Once all 32 runs were in the two caches, the first invocation was stopped; the duplicate runs it had in progress were discarded unfinished. No needed run was cut off or rerun.

```sh
cp logs/s7_graphs11.jsonl $TMPDIR/cache11.jsonl
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o $TMPDIR/s7-graphs
python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 18 \
    --graphs 'J?A^?oWWZB?' 'JW??A?^Fs{?' --threshold 2 \
    --jobs 4 --cache $TMPDIR/cache11.jsonl
```

Only finished runs enter the cache. [logs/s7_graphs11_m18f.jsonl](logs/s7_graphs11_m18f.jsonl) is the set of cache lines whose key is not in `logs/s7_graphs11.jsonl`, in cache order. It has 32 lines. Every key belongs to one of the 2 graphs and ends in ` T4096`, and no key repeats. [logs/s7_graphs11_m18f.log](logs/s7_graphs11_m18f.log) is the output of a final pass of the command above over the full cache, which started no run, followed by the checks below.

## Checks [computation]

- **Replay:** with `cat logs/s7_graphs11.jsonl logs/s7_graphs11_m18f.jsonl` as the cache, the command below prints both rows without starting a run: the cache file has 1,606 lines before and after and is byte-identical (`cmp`). Its output equals the final pass in the log line for line.

  ```sh
  cat logs/s7_graphs11.jsonl logs/s7_graphs11_m18f.jsonl > $TMPDIR/replay.jsonl
  python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 18 \
      --graphs 'J?A^?oWWZB?' 'JW??A?^Fs{?' --threshold 2 --jobs 4 --cache $TMPDIR/replay.jsonl
  ```

- **Fresh check:** two threshold runs, one per graph, were rerun with an empty cache: `J?A^?oWWZB? 5/16 T4096` (#2, `--chunks 5`) and `JW??A?^Fs{? 13/16 T4096` (#5, `--chunks 13`), each with `--graphs G --chunks J --threshold 2 --jobs 1 --cache <empty file>`. Each prints as `PARTIAL` (1/16 threshold runs, above: none). Every result field of both runs (`above denom nodes requests tails threshold`) equals the cached one. Only `cpu` differs: 11.9 vs 12.1 s and 15.0 vs 15.2 s. The commands, their output and the field-by-field comparison are at the end of the log.
- **Files:** `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty, and no existing file is changed. The new jsonl has 32 lines, 16 keys per graph, all ending in ` T4096`, all with `above` = 0, and none of them is in `logs/s7_graphs11.jsonl`.
- `scripts/check.sh --changed` passes (no Lean module changed).
