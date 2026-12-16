# S7 on eleven vertices, $m=17$, part A: 8 graphs

This is part A of 3 of the $m=17$ follow-up to [S7graphs11.md](S7graphs11.md) (task t-1b4a08e471). It covers these 8 of the 24 eleven-vertex graphs with odd girth at least seven and 17 edges. They are numbered as in [S7graphs11.md § Not finished](S7graphs11.md#not-finished-m--18-measured-cost-computation): #1 `JWDC?SIDWj?`, #4 `J??EEGyN@w?`, #7 `JW?I_STDSP_`, #10 `JL????NRs]?`, #13 `J??JeGwMCH_`, #16 `J???]C{NF_?`, #17 `JB??WYBJME?`, #22 `JG??@K]uC{?`.

**[Exact computation]** For each of the 8 graphs, all 8 runs are done, and the largest split average of the bound $B$ of [S7graphs.md](S7graphs.md) is **2**. The part took **14,058.3 CPU-s**. Of that, 13,208.7 CPU-s are the 62 new runs. The other 849.6 CPU-s are the 2 chunk-0 runs (#1 and #17) already in the committed cache.

**[Proved from the computation, via S7graphs.md]** So Conjecture S7 holds for these 8 graphs $H$ and every edge-first priority rule. By [S7graphs.md, "Rank inequality at arbitrary retentions"](S7graphs.md), the rank inequality $x(V)\le2$ holds on $\bar H$ for each of them. It holds at every retention vector and for randomized maximum-cardinality rules. No graph has $B>2$, so no exact $|K|$ follow-up is needed.

**Not claimed here:** the other 16 graphs with $m=17$ (parts B and C, [S7graphs11_m17b.md](S7graphs11_m17b.md) and [S7graphs11_m17c.md](S7graphs11_m17c.md)), and all graphs with $m\ge18$ (parts F and G, [S7graphs11_m18f.md](S7graphs11_m18f.md) and [S7graphs11_m18g.md](S7graphs11_m18g.md), certify four of them). Parts B and C were both accepted before this part was submitted. So, as the task asks, this commit also updates [S7graphs11.md](S7graphs11.md) (new [§ $m=17$](S7graphs11.md#m17-all-24-graphs-exact-computation), § Not finished now $m\ge18$, with the four graphs of parts F and G marked finished) and the ROADMAP.md eleven-vertex sentence for all 24 graphs with $m=17$.

## Results [exact computation]

These are the 8 rows of [logs/s7_graphs11_m17a.log](logs/s7_graphs11_m17a.log).

| # | graph6 | aut | edge-order orbits | pattern orbits | runs | prefix nodes | max $B$ | CPU-s | status |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|:--|
| #1 | `JWDC?SIDWj?` | 8 | 44,460,928,512,000 | 1,772 | 8/8 | 1,251,499,386 | 2 | 1,576.5 | [exact computation] |
| #4 | `J??EEGyN@w?` | 24 | 14,820,309,504,000 | 1,368 | 8/8 | 548,583,979 | 2 | 677.3 | [exact computation] |
| #7 | `JW?I_STDSP_` | 2 | 177,843,714,048,000 | 5,504 | 8/8 | 3,089,450,728 | 2 | 3,137.8 | [exact computation] |
| #10 | `JL????NRs]?` | 48 | 7,410,154,752,000 | 820 | 8/8 | 916,456,469 | 2 | 1,202.0 | [exact computation] |
| #13 | `J??JeGwMCH_` | 4 | 88,921,857,024,000 | 3,680 | 8/8 | 993,682,651 | 2 | 1,296.9 | [exact computation] |
| #16 | `J???]C{NF_?` | 16 | 22,230,464,256,000 | 1,602 | 8/8 | 693,569,981 | 2 | 866.2 | [exact computation] |
| #17 | `JB??WYBJME?` | 4 | 88,921,857,024,000 | 3,680 | 8/8 | 3,575,330,043 | 2 | 3,282.1 | [exact computation] |
| #22 | `JG??@K]uC{?` | 4 | 88,921,857,024,000 | 3,744 | 8/8 | 1,667,935,954 | 2 | 2,019.5 | [exact computation] |
| **total** | **8 graphs** | | **533,531,142,144,000** | **22,170** | **64** | **12,736,509,191** | **2** | **14,058.3** | |

"Runs" counts the $2^{17-14}=8$ runs per graph. "Prefix nodes" and "CPU-s" are sums over the 8 runs. CPU was measured on a shared 4-core host at load 10–15, so it is a measurement only. It counts only finished runs. Runs cut off by a turn's timeout were rerun and are not counted. The total row is the survey's `totals by (n, m)` line. Each graph's off-top witness, which attains $B=2$, follows its row in the log.

**Cost against the projections** of S7graphs11.md [measurement]: #1 took 1,576.5 CPU-s against 581.2 projected ($8\times$ its chunk-0 CPU of 72.65 s; the log rounds this to 581), a factor of 2.71. That is **outside** the stated factor of 2.5: the projection underestimated #1. #17 took 3,282.1 CPU-s against 6,215 projected, so the projection was 1.89 times the measured cost, within the factor of 2.5. The part took 14,058.3 CPU-s, against the task's estimate of about $1.5\cdot10^4$.

## Method

The method, the binary and the driver are those of [S7graphs11.md](S7graphs11.md), unchanged: `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty. The binary was built with `cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c`, without `NDEBUG`, so the per-pattern assertion that the covered subtrees add up to $(m-1)!$ is active. The survey also asserts tails = representatives × $(m-1)!$, per run and per graph.

**Commands.** This is [S7graphs11.md § Resume](S7graphs11.md) with the 8 ids. The cache began as a copy of the committed [logs/s7_graphs11.jsonl](logs/s7_graphs11.jsonl), which holds chunk 0 of #1 and #17. The same command was run 4 times over 3 turns (`--jobs 4`, 2026-12-15 21:54 to 2026-12-16 00:14), and each run resumed from the cache:

```sh
cp logs/s7_graphs11.jsonl $TMPDIR/cache11.jsonl
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o $TMPDIR/s7-graphs
python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 19 \
    --graphs 'JWDC?SIDWj?' 'J??EEGyN@w?' 'JW?I_STDSP_' 'JL????NRs]?' \
             'J??JeGwMCH_' 'J???]C{NF_?' 'JB??WYBJME?' 'JG??@K]uC{?' \
    --jobs 4 --cache $TMPDIR/cache11.jsonl
```

Only finished runs enter the cache. [logs/s7_graphs11_m17a.jsonl](logs/s7_graphs11_m17a.jsonl) is the set of cache lines whose key is not in `logs/s7_graphs11.jsonl`, in cache order. It has 62 lines, every key belongs to one of the 8 graphs, and no key repeats. [logs/s7_graphs11_m17a.log](logs/s7_graphs11_m17a.log) is the output of a final pass of the command above over the full cache, which started no run, followed by the fresh check.

## Checks [computation]

- **Replay:** with `cat logs/s7_graphs11.jsonl logs/s7_graphs11_m17a.jsonl` as the cache, the command below prints all 8 rows without starting a run: the cache file has 1,636 lines before and after. The output equals the survey section of the log apart from CPU (21 lines compared, 8 of them rows), and the replay took 6 s.

  ```sh
  cat logs/s7_graphs11.jsonl logs/s7_graphs11_m17a.jsonl > $TMPDIR/replay.jsonl
  python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 19 \
      --graphs 'JWDC?SIDWj?' 'J??EEGyN@w?' 'JW?I_STDSP_' 'JL????NRs]?' \
               'J??JeGwMCH_' 'J???]C{NF_?' 'JB??WYBJME?' 'JG??@K]uC{?' \
      --jobs 4 --cache $TMPDIR/replay.jsonl
  ```

- **Fresh check:** two runs from two graphs were rerun with an empty cache: `J???]C{NF_? 7/8` (#16) and `J??EEGyN@w? 7/8` (#4), each with `--graphs G --chunks 7 --jobs 1 --cache <empty file>`. Each prints as `PARTIAL` (1/8 runs, max $B$ so far 2). Every result field of both runs (`I denom nodes order requests scaled tails`) equals the cached one. Only `cpu` differs: 16.2 vs 15.7 s and 16.9 vs 16.7 s. The commands, their output and the field-by-field comparison are at the end of the log.
