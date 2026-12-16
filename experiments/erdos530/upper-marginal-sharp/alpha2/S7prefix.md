# Prefix mode: one (I, top) pattern as order-prefix sub-runs (t-46df7e7f2a)

**Why.** Threshold mode ([S7threshold.md](S7threshold.md)) and `--split` sub-lists split a graph's work only at whole pattern lines `I top`. Part D (t-f2fc0f8ef3) has one $m=19$ pattern that is too large for a bridge turn on its own: `JW??ww[O{w?` chunk 2/32, line `0 4`, i.e. $I=\emptyset$ and first edge 4 $=(3,6)$. It ran 45 and 48 minutes at about 0.25 core without finishing, and a run cut off at turn end loses everything. Prefix mode splits a single pattern by the next $r$ edges of the order, inside the C search.

## Interface

- C: `s7_graphs prefix T r n adj_0 … adj_{n-1}`, with $T\ge0$ in scaled units ($B\cdot2^n$) as in `threshold T`, and $1\le r\le m-1$. Each stdin line is `I e_0 e_1 … e_r` ($r+2$ integers). $I$ is disjoint from edge $e_0$ as before, and $e_0,\dots,e_r$ are distinct edges (asserted). The line runs `visit()` for $(I,e_0)$ with the incumbent seeded at $T$, exactly as threshold mode does, except that at depth $d<r$ it descends only into $e_{d+1}$. If the search stops on the prefix path at some depth $d<r$ (bound $\le$ incumbent, or no pending split), the line ends there.
- Each line covers exactly $(m-1-r)!$ tails wherever it stopped (a stop at depth $d<r$ counts $(m-1-r)!$, not $(m-1-d)!$), and the run asserts this per line. The output has the fields of `threshold T`: `requests tails nodes threshold above denom cpu`, plus `scaled I order` when `above=1`. A witness found at a stop above depth $r$ is completed with the line's remaining prefix edges first, so it is one of the line's own orders.
- `survey`, `threshold`, `evaluate` and `scores` are unchanged: with $r=0$ every new branch is dead and the tail completion is the old one. NDEBUG is still refused. `s7_graphs.py` is unchanged.

## Claim [proved]

Fix a graph, a pattern $(I,e_0)$ and $T$. The $(m-1)!/(m-1-r)!$ prefix lines with distinct $e_1,\dots,e_r$ (none equal to $e_0$) partition the $(m-1)!$ tails of $(I,e_0)$, and

> no tail of $(I,e_0)$ has $B\cdot2^n>T$ **iff** every prefix line reports `above=0`.

*Proof.* Each tail is an order of the $m-1$ edges other than $e_0$, and its first $r$ entries name exactly one line, so the lines' order sets partition the tails. In threshold and prefix mode the incumbent `best_scaled` starts at $T$ and changes only at a stop node with `upper_scaled > incumbent`. There `pending = 0`, so every split's $B$ is exact and every tail below that node has $B\cdot2^n$ equal to the new value, which is $>T$. So if no tail beats $T$, the incumbent stays $T$ in every line, and the line reports `above=0`. Then each node's processing (its `active` list, `total` and prune test) depends only on its path $e_0,\dots,e_d$. Conversely, let some tail beat $T$, and take the line that contains it. Restricted to the paths that start with that line's prefix, the line's tree is the whole run's tree with the same prune rule. Threshold mode's detection argument (S7threshold.md) applies along that tail's path. Every node on it has bound $\ge$ the tail's $B$, which is $>T$, so while the incumbent is still $T$ the path is never pruned by the bound, and it ends at a `pending = 0` stop that raises the incumbent. So the line reports `above=1`. If the incumbent was raised earlier, then too `above=1`. Within one multi-line run the incumbent only grows, so the run's `above` is the OR over its lines. $\square$

**Node relation (when every line reports `above=0`).** By the path-dependence above, the lines visit exactly the whole run's nodes. Each node at depth $\ge r$ belongs to the one line of its prefix. A depth-$d$ node on a prefix path with $d<r$ is visited by each of the $(m-1-d)!/(m-1-r)!$ lines that extend it, where the whole run visits it once. Let $R_d$ be the number of depth-$d$ nodes the whole run visits ($R_0=1$; $R_1$ is the number of $r=1$ lines with at least 2 nodes, and $R_1=m-1$ unless the root stops). Then
$$\sum_{\text{lines}}\text{nodes}=\text{nodes}_{\text{whole}}+\sum_{d<r}R_d\Bigl(\tfrac{(m-1-d)!}{(m-1-r)!}-1\Bigr).$$
For $r=1$ the extra term is $m-2$. For $r=2$ with $R_1=m-1$ it is $2(m-1)(m-2)-m$, which is 593 at $m=19$. If some line reports `above=1`, the later lines of the same run prune against the raised incumbent and the relation need not hold. Such a pattern needs an exact run, which is out of scope here.

## Tests

The binaries were built with `cc -O3 -std=c11 -Wall -Wextra -Werror` from this `s7_graphs.c` (NEW) and from main's b21b41f1 (MAIN). They ran on the shared 4-core host at load about 20. `s7_prefix_test.py` is the checker; it refuses `-O`.

1. **Unchanged modes** ([logs/s7_prefix_regress.log](logs/s7_prefix_regress.log); `python3 -IB s7_prefix_test.py regress MAIN NEW`). Both binaries ran the S7threshold.md CLI pair `J???Wwkof_?` and `J??W?QQWrE?` (all patterns) in threshold mode at $T=4096$ (`above=0`) and $T=4095$ (`above=1`, `scaled=4096` with the order), and in exact `survey`. They also ran `evaluate` and `scores` on `DLo` and `J???Wwkof_?`. All 10 outputs are identical apart from `cpu=`. The source change, `git diff b21b41f1 -- s7_graphs.c`, is in [logs/s7_prefix_source.diff](logs/s7_prefix_source.diff): it adds `prefix_r`/`prefix_edge`, the prefix-path descent and stop count in `visit()`, the line parsing in `survey()` and the argument parsing in `main()`, and nothing else.
2. **Partition** ([logs/s7_prefix_partition.log](logs/s7_prefix_partition.log); `python3 -IB s7_prefix_test.py partition NEW`, 533 C runs, 6 min wall). Each line is its own C run. Each pattern also gets one whole-pattern `threshold 4096` run, and every run reports `above=0`.
   | pattern | $m$ | whole nodes | $r$ | lines | $\sum$ nodes | extra |
   |---|---|---|---|---|---|---|
   | `JW??ww[O{w?` `10 8` | 19 | 99,316,439 | 1 | 18 | 99,316,456 | 17 |
   | `JW??ww[O{w?` `79 9` | 19 | 55,107,846 | 1 | 18 | 55,107,863 | 17 |
   | `JW??ww[O{w?` `25 15` | 19 | 67,636 | 1 | 18 | 67,653 | 17 |
   | `JW??ww[O{w?` `25 15` | 19 | 67,636 | 2 | 306 | 68,229 | 593 |
   | `J??W?QQWrE?` `0 0` | 14 | 14 | 1 | 13 | 26 | 12 |
   | `J??W?QQWrE?` `0 0` | 14 | 14 | 2 | 156 | 312 | 298 |

   The three $m=19$ whole-run node counts equal part D's single-pattern sub-runs quoted in the task. In every set the tails sum to $(m-1)!$, and the summed nodes equal the relation above exactly. In `J??W?QQWrE?` `0 0` every depth-1 node is a stop, so each $r=2$ line ends at depth $1<r$ and still counts $11!$ tails. This exercises the early-stop rule ($312=14+155+13\cdot11$).
3. **Detection** ([logs/s7_prefix_detect.log](logs/s7_prefix_detect.log); `python3 -IB s7_prefix_test.py detect NEW`). Six cached graphs were used (`DLo` = C₅ with $\max B=9/4$, `F@Ue?`, `H??HmRo`, `J???W_\`PSp?`, `J??W?QQWrE?`, `J???Wwkof_?`), each with the pattern $(I,e_0)$ of its cached maximizing order from logs/s7_graphs11.jsonl. All $r=1$ lines ran at $T=\max-1$ and at $T=\max$. At $T=\max-1$, at least one line reports `above=1` (for example lines $e_1\in\{1,4\}$ for C₅). Each reported order has $B=\max$ by survey's direct check (`check_witness`) and by the C `evaluate` mode, and it starts with its line's $e_0,e_1$. At $T=\max$ every line reports `above=0`. PASS.

## Use for part D

```sh
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o $TMPDIR/s7-graphs
# JW??ww[O{w? (n = 11, m = 19), pattern I = 0, e0 = 4 = (3,6), T = 2 * 2^11; one C run per line
for e in 0 1 2 3 5 6 7 8 9 10 11 12 13 14 15 16 17 18; do
  echo "0 4 $e" | $TMPDIR/s7-graphs prefix 4096 1 11 1028 516 3 1472 1472 1472 568 568 568 450 57
done
```
The pattern is settled (no tail above 2) iff all 18 lines print `above=0`, and their tails sum to $18!$. Per the Knuth estimate in t-46df7e7f2a, $e_1=7$ and $e_1=16$ carry about 40% each. If one of them still doesn't fit in a turn, split it with $r=2$: run the lines `0 4 7 e2` for all 17 values of $e_2\ne4,7$. These lines partition line `0 4 7` by the same claim (apply it to the $r=1$ line's tails).

## Files

`s7_graphs.c` (mode `prefix`), `s7_prefix_test.py`, this note, and the logs `logs/s7_prefix_source.diff`, `logs/s7_prefix_regress.log`, `logs/s7_prefix_partition.log` and `logs/s7_prefix_detect.log`. No cached jsonl, S7graphs11*.md or ROADMAP.md is changed.
