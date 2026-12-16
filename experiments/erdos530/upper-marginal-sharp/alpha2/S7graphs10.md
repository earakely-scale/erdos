# S7 on every graph of odd girth at least seven with ten vertices

**[Exact computation]** For each of the **136** non-bipartite graphs on ten vertices with odd girth at least seven (disconnected ones included), the largest split average of the bound $B$ of [S7graphs.md](S7graphs.md) is **2**. The search covers all 3,287,111,914,800 edge lists of these graphs (373,548,909,960 edge-list orbits) and every vertex order, through 203,404 orbit representatives $(I, e_{\rm first})$ and 117,118,931 visited edge prefixes, in 93.3 CPU seconds. Every graph has an off-top witness attaining 2, with $I$ disjoint from the first edge; the log prints it. No graph has max $B>2$, so no exact $|K|$ follow-up was needed. [Survey log, n ≤ 10](logs/s7_graphs10.log)

**[Proved from the computation]** Conjecture S7 therefore holds for every graph $H$ of odd girth at least seven on at most ten vertices and every edge-first priority rule. By [S7graphs.md, "Rank inequality at arbitrary retentions"](S7graphs.md), the rank inequality $x(V)\le2$ holds on $\bar H$ for these $H$, at every retention vector and for randomized maximum-cardinality rules. Nothing is claimed for eleven or more vertices except the odd cycles of [S7.md](S7.md) (t-920f518374, accepted as `1dfb1e38`).

**n = 11 was started but not finished here.** The measured cost is below. [S7graphs11.md](S7graphs11.md) resumed the committed partial run and completed every 11-vertex graph with at most 16 edges (1062 graphs, max $B=2$) [exact computation]. The 32 graphs with 17–19 edges are still open.

## Method [proved: S7graphs.md]

The bound $B$, its first-edge reduction, the prefix bound and the orbit reduction are exactly those of [S7graphs.md](S7graphs.md), §§"Splits and the edge-order bound" and "Complete graph and order enumeration". Only the size limits changed.

- `s7_graphs.c`: `MAX_N = 11`, `MAX_M = 20` ($20! < 2^{64}$). The table `prefix_neighbors[used][x]`, with $2^m\cdot2^n$ entries, is replaced by the same union computed on demand from the prefix's edges. The count of covered edge lists is a 128-bit counter, since summed over patterns it exceeds $2^{64}$ at $n=11$, $m=19$. The per-pattern assertion that the covered subtrees add to $(m-1)!$ is unchanged.
- `s7_graphs.py`: `--max-n {9,10,11}`, `--jobs` (parallel C runs), `--cache` (JSON lines of finished runs, for resuming). For $m>14$ the representatives of one graph are dealt into $2^{m-14}$ chunks, one C run each. Each run returns the exact maximum over its own representatives, since it prunes only against a value it has attained. So the graph's maximum is the largest chunk maximum. Requests, tails and nodes are summed, and the driver still asserts that tails = representatives × $(m-1)!$ and re-evaluates the attaining order directly in Python.
- **Regression [computation]:** with `--max-n 9` the survey rows are identical to [logs/s7_graphs.log](logs/s7_graphs.log) except the CPU column. The $n\le9$ rows inside `logs/s7_graphs10.log` are the same rows, and the $C_5$ control is again $9/4$.

## Graph counts [proved + computation]

A shortest odd cycle is induced. Deleting a vertex off a shortest odd cycle keeps the graph non-bipartite with odd girth at least seven, so every graph on $n$ vertices is a one-vertex extension of one on $n-1$ vertices, unless it is $C_n$ itself ($n$ odd). The generator extends every graph on $n-1$ vertices by every neighbourhood, discards graphs with an odd closed walk of length at most five, canonicalizes with [../search/graphs.py](../search/graphs.py), and adds $C_n$ for odd $n$.

| $n$ | graphs | by edge count $m$ |
|---:|---:|:---|
| 7 | 1 | 7:1 |
| 8 | 3 | 7:1, 8:1, 9:1 |
| 9 | 22 | as in S7graphs.md |
| 10 | 136 | 7:1, 8:2, 9:9, 10:22, 11:39, 12:34, 13:21, 14:6, 15:2 |
| 11 | 1094 | 7:1, 8:2, 9:10, 10:31, 11:106, 12:200, 13:270, 14:231, 15:147, 16:64, 17:24, 18:6, 19:2 |

Cross-checks [computation, [crosscheck log](logs/s7_graphs10_crosscheck.log)]:
- The 7–9 counts 1/3/22 are those of S7graphs.md, and the rows match its log.
- The independent triangle-free augmentation `tf_graphs` of [alpha2_check.py](alpha2_check.py), filtered by its own `bipartite` and `odd_girth`, agrees **graph by graph** for $n=7,\dots,10$. For $n=11$ it would need all ~$10^5$ triangle-free graphs and is too slow in Python.
- Sampled completeness for $n=10,11$: 20,000 random graphs per $n$, grown edge by edge in random order while avoiding odd closed walks of length ≤ 5 and stopped at a random length. Every non-bipartite one (2,224 at $n=10$, 3,403 at $n=11$) canonicalizes into the list. They hit 129 of the 136 and 742 of the 1094 graphs. Every listed graph is checked to be non-bipartite with no short odd walk.

## C against exact Python [computation]

`crosscheck --max-n 11 --reference alpha2_check.py` evaluates 100 seeded random (edge order, vertex order) rules on every graph with $n\le9$ (as before), plus 9 graphs at $n=10$ and 9 at $n=11$: 8 evenly spaced in the sorted list plus the densest. For each rule and every intersection $I$, the C `evaluate` mode's integer split sums of $|K|$ and of $B$ equal the Python sums computed from `alpha2_check.py`'s `rule_from_orders`/`pivots`. In total that is 4,500 rules and 3,984,000 pattern sums. The C side also checks $|K|\le B$, $B\le$ every partial-prefix bound, and $B\le2$ when $I$ meets the first edge. The sampled maximum of the actual average is 2 on all 18 new graphs. The $C_5$ excess 68/32 = 17/8 and the plain-Python controls ($C_5$: 9/4, $C_7$: 2) are reproduced.

## Cost, and why n = 11 is not finished [computation]

The table gives the measured CPU seconds per C run on this shared 4-core host, at load 12–20. $n=10$ is the complete run; $n=11$ is from the runs finished when this note was written: the first 316 lines of `logs/s7_graphs11.jsonl`, which was then `logs/s7_graphs11_partial.jsonl`.

| $m$ | $n=10$: graphs, mean s/graph | $n=11$: runs done, mean s/run | runs per graph ($n=11$) |
|---:|:---|:---|---:|
| ≤ 12 | 107, ≤ 0.37 | 116, ≤ 0.93 | 1 |
| 13 | 21, 1.1 | 22, 2.9 | 1 |
| 14 | 6, 4.4 | 8, 9.7 | 1 |
| 15 | 2, 13.1 (2 runs each) | 4, 17.9 | 2 |
| 19 | — | 1, 290.7 | 32 |

Extrapolating by edge count, a factor of about 3 per extra edge, gives about $4.8\cdot10^4$ CPU-s (≈ 13 CPU-h) for all of $n=11$. About $1.9\cdot10^4$ CPU-s of that is the two graphs with $m=19$, at 32 runs of ≈ 290 s each. At this host's load that is several turns, so the full run is left as a follow-up. **[Partial computation]** When this note was written, 148 of the 1094 graphs at $n=11$ were complete (every chunk run), all with max $B=2$, and no finished run exceeded 2. This is recorded in the committed cache only and is not claimed in the result above.

The resumed run, its full per-edge-count costs (about 5× per extra edge, not 3×) and the resume commands for $m\ge17$ are in [S7graphs11.md](S7graphs11.md).

## Reproduction

```sh
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o /tmp/s7-graphs
python3 -IB s7_graphs.py survey /tmp/s7-graphs --max-n 10 --jobs 4          # about 1.5 min wall
python3 -IB s7_graphs.py crosscheck /tmp/s7-graphs --max-n 11 --reference alpha2_check.py
python3 -IB s7_graphs.py survey /tmp/s7-graphs                              # the n <= 9 log
```

The crosscheck takes about 10 CPU-min, most of it `tf_graphs(10)`. `python3 -O s7_graphs.py` refuses to run, and the C file refuses to compile with `NDEBUG`.
