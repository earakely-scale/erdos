# S7 on eleven vertices, $m=17$, part C: 8 graphs

This is part C of 3 of the $m=17$ follow-up to [S7graphs11.md](S7graphs11.md) (task t-69f2fb64d6). It covers these 8 of the 24 eleven-vertex graphs with odd girth at least seven and 17 edges. They are numbered as in [S7graphs11.md § Not finished](S7graphs11.md): #3 `J_CaCWKKhd?`, #6 `JB?_WYB_qP_`, #9 `JL??WWKO{F?`, #12 `J??F?w[NEB?`, #15 `J??@F?]Few?`, #18 `JG?i_oW_{J?`, #21 `JB??@@Mbs]?`, #24 `J??HhjGqF_?`.

**[Exact computation]** For each of the 8 graphs, all 8 runs are done, and the largest split average of the bound $B$ of [S7graphs.md](S7graphs.md) is **2**. The part took **13,351.8 CPU-s**. Of that, 12,728.1 CPU-s are the 62 new runs. The other 623.7 CPU-s are the 2 chunk-0 runs (#9 and #21) already in the committed cache.

**[Proved from the computation, via S7graphs.md]** So Conjecture S7 holds for these 8 graphs $H$ and every edge-first priority rule. By [S7graphs.md, "Rank inequality at arbitrary retentions"](S7graphs.md), the rank inequality $x(V)\le2$ holds on $\bar H$ for each of them. It holds at every retention vector and for randomized maximum-cardinality rules. No graph has $B>2$, so no exact $|K|$ follow-up is needed.

**Not claimed:** the other 16 graphs with $m=17$ (part A, t-1b4a08e471, and part B, [S7graphs11_m17b.md](S7graphs11_m17b.md)), and all graphs with $m\ge18$. Part A was not yet accepted when this part was submitted, so [S7graphs11.md § Not finished](S7graphs11.md) and ROADMAP.md are left unchanged, as the task asks.

## Results [exact computation]

These are the 8 rows of [logs/s7_graphs11_m17c.log](logs/s7_graphs11_m17c.log).

| # | graph6 | aut | edge-order orbits | pattern orbits | runs | prefix nodes | max $B$ | CPU-s | status |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|:--|
| #3 | `J_CaCWKKhd?` | 4 | 88,921,857,024,000 | 3,024 | 8/8 | 1,194,114,192 | 2 | 1,528.1 | [exact computation] |
| #6 | `JB?_WYB_qP_` | 4 | 88,921,857,024,000 | 3,488 | 8/8 | 4,448,343,408 | 2 | 4,156.3 | [exact computation] |
| #9 | `JL??WWKO{F?` | 24 | 14,820,309,504,000 | 1,008 | 8/8 | 1,151,597,723 | 2 | 1,289.6 | [exact computation] |
| #12 | `J??F?w[NEB?` | 24 | 14,820,309,504,000 | 1,368 | 8/8 | 651,981,383 | 2 | 906.0 | [exact computation] |
| #15 | `J??@F?]Few?` | 24 | 14,820,309,504,000 | 1,368 | 8/8 | 732,444,721 | 2 | 1,011.0 | [exact computation] |
| #18 | `JG?i_oW_{J?` | 4 | 88,921,857,024,000 | 2,776 | 8/8 | 1,852,716,608 | 2 | 1,865.0 | [exact computation] |
| #21 | `JB??@@Mbs]?` | 12 | 29,640,619,008,000 | 1,952 | 8/8 | 1,947,401,952 | 2 | 2,281.2 | [exact computation] |
| #24 | `J??HhjGqF_?` | 32 | 11,115,232,128,000 | 810 | 8/8 | 229,137,350 | 2 | 314.6 | [exact computation] |
| **total** | **8 graphs** | | **351,982,350,720,000** | **15,794** | **64** | **12,207,737,337** | **2** | **13,351.8** | |

"Runs" counts the $2^{17-14}=8$ runs per graph. "Prefix nodes" and "CPU-s" are sums over the 8 runs. CPU was measured on a shared 4-core host at load 10–16, so it is a measurement only. It counts only finished runs. Runs cut off by a turn's timeout were rerun and are not counted. The total row is the survey's `totals by (n, m)` line. Each graph's off-top witness, which attains $B=2$, follows its row in the log.

**Cost against the projections** of S7graphs11.md [measurement]: the projections are $8\times$ the chunk-0 CPU, unrounded. #9 took 1,289.6 CPU-s against 824.7 projected ($8\times103.09$), so it took 1.56 times the projection. #21 took 2,281.2 CPU-s against 4,164.6 projected ($8\times520.58$), so the projection was 1.83 times the measured cost. Both are within the stated factor of 2.5. The part took 13,351.8 CPU-s, against the task's estimate of about $1.5\cdot10^4$.

## Method

The method, the binary and the driver are those of [S7graphs11.md](S7graphs11.md), unchanged: `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty. The binary was built with `cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c`, without `NDEBUG`, so the per-pattern assertion that the covered subtrees add up to $(m-1)!$ is active. The survey also asserts tails = representatives × $(m-1)!$, per run and per graph.

**Commands.** This is [S7graphs11.md § Resume](S7graphs11.md) with the 8 ids. The cache began as a copy of the committed [logs/s7_graphs11.jsonl](logs/s7_graphs11.jsonl), which holds chunk 0 of #9 and #21. The same command was run with `--jobs 4` over 4 turns (2026-12-16 00:41 to 03:37), each time under a timeout and resuming from the cache. Four of these invocations added runs to the cache. One 7-minute invocation finished no run, and one launch died at once with an empty log; neither changed the cache.

```sh
cp logs/s7_graphs11.jsonl $TMPDIR/cache11.jsonl
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o $TMPDIR/s7-graphs
python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 19 \
    --graphs 'J_CaCWKKhd?' 'JB?_WYB_qP_' 'JL??WWKO{F?' 'J??F?w[NEB?' \
             'J??@F?]Few?' 'JG?i_oW_{J?' 'JB??@@Mbs]?' 'J??HhjGqF_?' \
    --jobs 4 --cache $TMPDIR/cache11.jsonl
```

Only finished runs enter the cache. [logs/s7_graphs11_m17c.jsonl](logs/s7_graphs11_m17c.jsonl) is the set of cache lines whose key is not in `logs/s7_graphs11.jsonl`, in cache order. It has 62 lines, every key belongs to one of the 8 graphs, and no key repeats. [logs/s7_graphs11_m17c.log](logs/s7_graphs11_m17c.log) is the output of a final pass of the command above over the full cache, which started no run, followed by the fresh check.

## Checks [computation]

- **Replay:** with `cat logs/s7_graphs11.jsonl logs/s7_graphs11_m17c.jsonl` as the cache, the command below prints all 8 rows without starting a run: the cache file has 1,636 lines before and after. The output equals the survey section of the log apart from CPU (21 lines compared, 8 of them rows), and the replay took 6 s.

  ```sh
  cat logs/s7_graphs11.jsonl logs/s7_graphs11_m17c.jsonl > $TMPDIR/replay.jsonl
  python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 19 \
      --graphs 'J_CaCWKKhd?' 'JB?_WYB_qP_' 'JL??WWKO{F?' 'J??F?w[NEB?' \
               'J??@F?]Few?' 'JG?i_oW_{J?' 'JB??@@Mbs]?' 'J??HhjGqF_?' \
      --jobs 4 --cache $TMPDIR/replay.jsonl
  ```

- **Fresh check:** two runs from two graphs were rerun with an empty cache: `J_CaCWKKhd? 2/8` (#3, `--chunks 2`) and `JB?_WYB_qP_ 3/8` (#6, `--chunks 3`), each with `--graphs G --chunks J --jobs 1 --cache <empty file>`. Each prints as `PARTIAL` (1/8 runs, max $B$ so far 2). Every result field of both runs (`I denom nodes order requests scaled tails`) equals the cached one. Only `cpu` differs: 60.9 vs 61.0 s and 236.6 vs 233.1 s. The commands, their output and the field-by-field comparison are at the end of the log.
