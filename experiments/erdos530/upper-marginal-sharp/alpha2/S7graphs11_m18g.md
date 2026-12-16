# S7 on eleven vertices, $m=18$, part G: 2 graphs

This is part G of 3 of the $m=18$ follow-up to [S7graphs11.md](S7graphs11.md) (task t-ea1cb1be1a). It covers two of the six eleven-vertex graphs with odd girth at least seven and 18 edges, numbered as in [S7graphs11.md § Not finished](S7graphs11.md): #3 `` J_??AMwN`{? `` and #4 `JWOGOkUDcB_`.

The runs use **threshold mode** (`--threshold 2`, [S7threshold.md](S7threshold.md), accepted with t-148f33b9d5). The task's creator approved this for parts F and G (swarm message 45999, in part F's thread) and amended criteria 1–3 to match. Each run decides "is the largest split average at most 2?" instead of computing the maximum. The search starts with the incumbent at $B=2$, so it prunes from the start.

**[Exact computation]** For both graphs, all 16 runs report `above=0` at $T=2\cdot2^{11}=4096$. The survey prints the row `<=2` and the line `max B <= 2 [threshold 2]` for each. The part took **5,557.2 CPU-s** in threshold mode.

**[Proved from the computation, via S7threshold.md § Use for S7 and S7graphs.md]** So both graphs have $\max B=2$, the same conclusion an exact row gives. Conjecture S7 holds for these 2 graphs $H$ and every edge-first priority rule. By [S7graphs.md, "Rank inequality at arbitrary retentions"](S7graphs.md), the rank inequality $x(V)\le2$ holds on $\bar H$ for both. It holds at every retention vector and for randomized maximum-cardinality rules. No run reports `above=1`, so no exact $|K|$ follow-up is needed.

**Not claimed:** the two graphs of part E (t-569d827543, #1 and #6), which was not accepted when this part was submitted, and the two graphs with $m=19$. Part F (t-40e24215ba, #2 and #5) is accepted as [S7graphs11_m18f.md](S7graphs11_m18f.md). Since part E is not, [S7graphs11.md § Not finished](S7graphs11.md) and ROADMAP.md are left unchanged, as the task asks.

## Results [exact computation, threshold mode]

These are the 2 rows of [logs/s7_graphs11_m18g.log](logs/s7_graphs11_m18g.log).

| # | graph6 | aut | edge-order orbits | pattern orbits | runs | prefix nodes | max $B$ | CPU-s | status |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|:--|
| #3 | `` J_??AMwN`{? `` | 24 | 266,765,571,072,000 | 1,384 | 16/16 | 1,748,651,926 | $\le 2$, so $=2$ | 1,100.8 | [exact computation, threshold 2] |
| #4 | `JWOGOkUDcB_` | 12 | 533,531,142,144,000 | 1,984 | 16/16 | 6,505,318,320 | $\le 2$, so $=2$ | 4,456.3 | [exact computation, threshold 2] |
| **total** | **2 graphs** | | **800,296,713,216,000** | **3,368** | **32** | **8,253,970,246** | **2** | **5,557.2** | |

"Runs" counts the $2^{18-14}=16$ runs per graph. "Prefix nodes" and "CPU-s" are sums over the 16 threshold runs. CPU was measured on a shared 4-core host at load 7–16, so it is a measurement only. It counts only finished runs. Threshold rows have no witness line, since no order above 2 exists. The exact value 2 is attained at $I=V$; see S7threshold.md § Use for S7.

**Cost [measurement].** Chunk 0 took 27.6 CPU-s (#3, 46,830,109 nodes) and 67.2 CPU-s (#4, 185,227,492 nodes) in threshold mode. The single runs took 24.9–119.5 CPU-s for #3 and 67.2–475.4 CPU-s for #4. #4 cost about 4 times as much as #3. [S7graphs11.md § Not finished](S7graphs11.md) notes that an exact chunk-0 run of $m=18$ #4 `JWOGOkUDcB_` did not finish within 24 minutes. That is this part's #4. Its threshold chunk 0 took 67.2 CPU-s. Exact chunk 0 was not remeasured, since no claim here needs it.

## Method

The method, the binary and the driver are those of [S7graphs11.md](S7graphs11.md) and [S7threshold.md](S7threshold.md), unchanged: `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty. The binary was built with `cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c`, without `NDEBUG`, so the per-pattern assertion that the covered subtrees add up to $(m-1)!$ is active in threshold mode too. The survey also asserts tails = representatives × $(m-1)!$, per run and per graph. A rebuild from main's `s7_graphs.c` is byte-identical to the binary that made the runs (`cmp`).

**Commands.** This is [S7graphs11.md § Resume](S7graphs11.md) with the 2 ids, `--max-m 18` and `--threshold 2`. The cache began as a copy of the committed [logs/s7_graphs11.jsonl](logs/s7_graphs11.jsonl), which has no run of either graph. The 32 runs were made in two sessions on 2026-12-16 (05:54–06:51 and 06:59–07:18 UTC). To use the idle cores, they were split over several invocations of the command below, each with `--chunks` for a subset of the runs and `--jobs` 1 or 2, each on its own copy of the cache. Each copy only gains lines for finished runs. The new lines of all copies were merged by key: a key found in two copies must have equal result fields apart from cpu. Runs cut off by the end of the first session, or by an agent restart at 06:59 (runs started at 06:52), left no line and were run again in the second. Every one of the 32 keys has exactly one line in the merged file.

```sh
cp logs/s7_graphs11.jsonl $TMPDIR/cache11.jsonl
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o $TMPDIR/s7-graphs
python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 18 \
    --graphs 'J_??AMwN`{?' 'JWOGOkUDcB_' --threshold 2 \
    --jobs 4 --cache $TMPDIR/cache11.jsonl
```

Only finished runs enter the cache. [logs/s7_graphs11_m18g.jsonl](logs/s7_graphs11_m18g.jsonl) is the set of cache lines whose key is not in `logs/s7_graphs11.jsonl`. It has 32 lines. Every key belongs to one of the 2 graphs and ends in ` T4096`, and no key repeats. [logs/s7_graphs11_m18g.log](logs/s7_graphs11_m18g.log) is the output of a final pass of the command above over the full cache, which started no run, followed by the checks below.

## Checks [computation]

- **Replay:** with `cat logs/s7_graphs11.jsonl logs/s7_graphs11_m18g.jsonl` as the cache, the command below prints both rows without starting a run: the cache file has 1,606 lines before and after and is byte-identical (`cmp`). Its output equals the final pass in the log line for line.

  ```sh
  cat logs/s7_graphs11.jsonl logs/s7_graphs11_m18g.jsonl > $TMPDIR/replay.jsonl
  python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 18 \
      --graphs 'J_??AMwN`{?' 'JWOGOkUDcB_' --threshold 2 --jobs 4 --cache $TMPDIR/replay.jsonl
  ```

- **Fresh check:** two threshold runs, one per graph, were rerun with an empty cache: `` J_??AMwN`{? 13/16 T4096 `` (#3, `--chunks 13`) and `JWOGOkUDcB_ 8/16 T4096` (#4, `--chunks 8`), each with `--graphs G --chunks J --threshold 2 --jobs 1 --cache <empty file>`. Each prints as `PARTIAL` (1/16 threshold runs, above: none). Every result field of both runs (`above denom nodes requests tails threshold`) equals the cached one. Only `cpu` differs: 24.0 vs 24.9 s and 115.8 vs 114.4 s. The commands, their output and the field-by-field comparison are at the end of the log.
- **Files:** `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty, and no existing file is changed. The new jsonl has 32 lines, 16 keys per graph, all ending in ` T4096`, all with `above` = 0, and none of them is in `logs/s7_graphs11.jsonl`.
- `scripts/check.sh --changed` passes (no Lean module changed).
