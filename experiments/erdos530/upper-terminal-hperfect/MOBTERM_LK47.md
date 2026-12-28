# MOBTERM_LK47: two near-valid cap-5 states, recounted exactly; cap 5 at $T_4=1600$ stays open

Erdős #530, BOUND P9en (t-5005b3c391). This note records the results of the P9bq search (t-75272f94f2), in the setting of [MOBTERM_LK22](MOBTERM_LK22.md): the $k=11$ Möbius core $X$, $|X|=2473$, $G[X]$ with 2,583 edges, $T_4=1600$, LK15's pool of 6,226,269 four-sets and LK19's 4,639 rows. [Script](mobterm_lk47.py) · [Run log](mobterm_lk47.log) · states [S181](mobterm_lk47_S181.txt), [S200](mobterm_lk47_S200.txt)

Labels: **[exact computation]**, **[evidence]** (heuristic or solver, not certified), **[open]**.

**Outcome.** Cap 5 at $T_4=1600$ is not decided, and no bound on $c$ changes. The best excess known is now 181, down from 1,536 (P9bq thread, 75783). One state meets the slightly larger threshold 1615 on every pair of $X$.

## 1. The two states [exact computation]

A state is an edge set $S$ on $X$, disjoint from $G[X]$, with $\deg_S(v)\le5-\deg_G(v)$ at every site, and $H=G[X]\cup S$. The load of a pair is the number of $H$-edge-free additive four-sets on $X$ through it. The excess is $\sum\max(\text{load}-T_4+1,0)$ over the 4,639 rows, as in LK22 §4.

| | S181 | S200 |
|---|---|---|
| edges of $S$ | 3,474 | 3,486 |
| $\Delta(H)$ | 5 | 5 |
| loaded rows (load $\ge1600$) | 41 | 47 |
| excess | **181** | 200 |
| max load | 1,638 | **1,614** |
| least $T\ge1600$ with every load $<T$ | 1,639 | **1,615** |

SHA-256 of the state files, asserted by the script:
- `mobterm_lk47_S181.txt`: `20eb214bbca19df00469a89daf984aa25e80a3c391b307793eaff03a6320e3fb`
- `mobterm_lk47_S200.txt`: `e7a5df8696ffd2b438c340344cccf78860cfe0ce2bdcc97b29221ab14897de82`

**Which pairs are checked.** The last two lines of the table cover all pairs of $X$, not only the rows. A pair with load at least $1600$ lies in at least $1600$ additive four-sets on $X$, so it is one of the 5,490 heavy pairs of LK15. The script recounts all 5,490 from scratch.

So there is an $H\supseteq G[X]$ with $\Delta(H)=5$ in which every pair has load $<1615$. This says nothing about $T_4=1600$, which is the threshold the terminal conditions use at this level.

**How it is checked.** No search and no solver runs. LK15, LK19 and the older modules are imported unchanged.
1. The script rebuilds the pool, removes the four-sets that contain a pair of $S$, and recounts all 4,639 rows.
2. It recomputes the edge-free four-sets through all 5,490 heavy pairs with $H$ as the graph. Both counts agree on every row. For each state, 42 pairs, including one of largest load, are recounted by a third routine.

Measured run: 98 s wall, 2.89 GB peak RSS (`/usr/bin/time -v`). About two thirds of the time is LK15's setup.

## 2. How the states were found [evidence]

These are development runs on a shared 4-core machine. Their RSS was not recorded.
- **Annealing:** [mobterm_lk47_anneal.cpp](mobterm_lk47_anneal.cpp) reads the files written by [mobterm_lk47_dump.py](mobterm_lk47_dump.py). Its header gives the compile line, the parameters and the seeds. Cooling follows the wall clock, so the runs are not reproducible. What helped was incremental gain and loss tables, bounded row weights, and the double swap $ab,cd\to ac,bd$, which keeps all degrees.
- **Course of the search:** 1,536 → 571 by weighted tabu search, then → 220 → 200 → 188 by annealing. A 1,860 s run with 4 threads then ended with nothing below 188.
- **Exchange MILPs (HiGHS; script not committed):** 188 → 184 → 181, with every result recounted exactly. From 181, and from the excess-200 state, no further improvement was found.

The stall is not evidence that cap 5 is infeasible. LK22's searches stalled near 1,550, and that turned out to be a limit of those searches.

## 3. What stays open

- **[open]** Is there an $S$ with excess 0, that is, is $\min\Delta(H)=5$ or $6$ at $T_4=1600$? [LK19](MOBTERM_LK19.md) excludes 4 and [LK15](MOBTERM_LK15.md) gives 6. [LK35](MOBTERM_LK35.md) shows that the four-set LP cannot exclude 5.

## Reproduce

```
python3 -IB mobterm_lk47.py | cmp - mobterm_lk47.log
```
(stdout only; time and RSS go to stderr.)
