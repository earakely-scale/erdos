# Searching for a counterexample to S7 on the 13- and 15-cycles

**[computation]** The largest split-average bound found was **2 on both cycles**, attained by an explicit vertex order in each case. For 426,354 edge lists on $C_{13}$ and 267,948 on $C_{15}$, the full search checked every split at every intersection disjoint from the first edge. The top-edge lemma below covers the other intersections. The universal statement for each cycle remains open.

The full objective $F$ uses the bound for all vertex orders. The reduced objective $U$ concentrates on patterns left after two proved reductions below. Counts of distinct lists are per run and may overlap across objectives.

| Cycle | Objective | Distinct edge lists | Unrestricted restarts | Restarts per second-edge distance | Largest value | CPU seconds |
|---|---|---:|---:|---:|---:|---:|
| $C_{13}$ | [Full](s7search/search13.log) | 426,354 | 768 | 96 | $2$ | 267.478 |
| $C_{15}$ | [Full](s7search/search15.log) | 267,948 | 256 | 48 | $2$ | 1,198.913 |
| $C_{13}$ | [Reduced](s7search/residual13.log) | 344,884 | 384 | 64 | $909/512$ | 52.731 |
| $C_{15}$ | [Reduced](s7search/residual15.log) | 419,011 | 256 | 48 | $1809/1024$ | 277.106 |

The increasing vertex order attains each reported value. The final column gives the sum of the **actual** common-pivot counts divided by the number of splits, with the numerator and denominator before cancellation.

| Cycle and objective | Edge order, highest priority first | Intersection $I$ | Actual average |
|---|---|---|---:|
| $C_{13}$, $F$ | 0, 12, 1, 11, 3, 5, 4, 8, 6, 2, 10, 9, 7 | $\{2,12\}$ | $4096/2048$ |
| $C_{15}$, $F$ | 0, 1, 14, 13, 2, 3, 6, 10, 8, 9, 11, 5, 7, 4, 12 | $\{2,14\}$ | $16384/8192$ |
| $C_{13}$, $U$ | 0, 12, 11, 1, 10, 8, 3, 7, 2, 9, 4, 6, 5 | $\{2,10\}$ | $3636/2048$ |
| $C_{15}$, $U$ | 0, 14, 13, 1, 12, 3, 2, 9, 6, 8, 5, 4, 10, 7, 11 | $\{2,12\}$ | $14472/8192$ |

**Terminal local maxima [computation].** Among unrestricted $F$ restarts, 766 of 768 on $C_{13}$ and 255 of 256 on $C_{15}$ finished at 2. The other three finished at $13/8$. With the second edge held at distance $d$, every $F$ restart finished at 2 for $d=1$, $7/4$ for $d=2$, $13/8$ for $d=3$, and $3/2$ for $d\ge4$.

The unrestricted $U$ restarts on $C_{13}$ finished at $909/512$ (91), $7/4$ (292), and $13/8$ (1). On $C_{15}$ they finished at $1809/1024$ (40), $7/4$ (215), and $13/8$ (1). The run logs above give every restart and the distributions by fixed distance, tie-breaker, second-largest value and multiplicity. Each terminal neighborhood was checked in full.

## The split average

Let $H=C_n$, with vertices numbered from 0 and edge $e_j=\{j,j+1\bmod n\}$. These are the possible two-vertex selections in the antihole $G=\overline H$. A priority rule $f(Y)$ selects the first listed edge inside $Y$, otherwise the first listed vertex of $Y$, with $f(\varnothing)=\varnothing$. Write $P(Y)=\{v:v\in f(Y\cup\{v\})\}$. Fix the intersection $I$ of two copies whose union is the full cycle. Each split $S\subseteq D=V\setminus I$ gives $X=I\cup S$ and $X'=V\setminus S$. S7 asks whether the average of $|P(X)\cap P(X')|$ over these splits is at most 2 on odd cycles of length at least 7.

With an edge in both copies, set $B(S)=|P(X)\cap P(X')|$. On such a copy, adding a vertex still leaves an edge, so the pivot set depends only on edge priority. If $X$ is edgeless, use

$$B(S)=\mathbf1_{\{X\cap P(X')\ne\varnothing\}}+|f(X')\setminus X|.$$

Use the symmetric expression if $X'$ is edgeless. The odd cycle prevents both copies from being edgeless, since $X$ and $V\setminus X\subseteq X'$ would give a two-colouring. Common pivots inside an edgeless $X$ must belong to its selected singleton, and common pivots outside $X$ must belong to $f(X')$. Thus $B$ bounds the true count for every vertex order. This is the edge-list reduction in Lemma 1 of the S7 experiment (task t-920f518374).

Rotate so $e_0$ comes first. If $I$ contains 0 or 1, at least one copy contains $e_0$, and its pivot set is exactly $\{0,1\}$. The search therefore maximizes

$$F(E)=\max_{I\cap\{0,1\}=\varnothing}\ 2^{-|D|}\sum_{S\subseteq D} B(S)$$

over edge lists $E$. Each evaluation uses all these $I$ and all their splits. A list with $F(E)\le2$ satisfies the true bound for every vertex order.

For the $\alpha=2$ rank facet of $\overline C_n$, the true common-pivot averages determine the full-support Bernstein coefficients. The proper induced subgraphs of $C_n$ are bipartite. [Bernstein formulation](../cmax/NOTES.md)

## Two pattern reductions [proved]

**Deleting an edge.** Suppose an edge $e$ loses to an earlier edge on the vertex set $I\cup e$. On every superset of $I$ containing $e$, that earlier edge is still present. Deleting $e$ therefore preserves every selection on a superset of $I$, including all selections used to compute either pivot set. The cycle becomes a path. In a bipartite graph, any priority rule has split average at most 2.

For the last assertion, take one part $A$ of the bipartition. Each selection contains at most one vertex of $A$. If $A$ contributes two common pivots, one is $s\in S$ selected by $f(X)$ and the other is $t\in D\setminus S$ selected by $f(X')$. Exchange $s$ and $t$ between the copies. The first new selection equals $f(X\cup\{t\})$, since this contains $t$, omits $s$, and removing an unselected vertex preserves the best choice. The other new selection likewise contains $s$. Adding either vertex back to its former copy selects the other, so both lose common-pivot status. Every other $A$-vertex belongs to a copy whose selection already uses $s$ or $t$. The two new selections identify $s,t$, so this injects splits with two common pivots in $A$ into splits with zero. The average for each part is at most 1. This is the clique-swap argument of the alpha-two rank-facet experiment (task t-20fcb0df8f, §2).

An edge wins on $I\cup e$ for **every** $e$ precisely when both of the following conditions hold.

1. For every $v\in I$, $e_{v-2}$ precedes $e_{v-1}$, and $e_{v+1}$ precedes $e_v$.
2. Every edge internal to $I$ is the last edge of the list.

Indeed, any competitor on $I\cup e_j$ is internal to $I$ or is $e_{j-1}$ with $j-1\in I$ or $e_{j+1}$ with $j+2\in I$. If an edge internal to $I$ precedes $e_j$, it beats $e_j$ on $I\cup e_j$. The two comparisons in (1) exclude a win by an adjacent competitor. In particular $I$ cannot contain two vertices at distance two, since their required comparisons conflict. Stepping by two visits all vertices of an odd cycle, so $|I|\le(n-1)/2$ for every remaining pattern.

**A family of exact equalities.** Suppose $e_1$ and $e_{n-1}$ occupy priority positions two and three, in either order. Take $I$ disjoint from $\{0,1\}$ and containing $\{2,n-1\}$. If 0 and 1 are together, their copy has pivot set $\{0,1\}$ and both vertices are pivotal in the other copy. The edgeless-side formula also gives 2 if needed. If 0 and 1 are separated, the two winners are $\{0,n-1\}$ and $\{1,2\}$. Each of the vertices $2,n-1$ lies in both copies and wins in just one. Adding the missing top endpoint to either copy selects $e_0$. Hence the common pivots are exactly 0 and 1 in every split. All $2^{n-4}$ such intersections have $B(S)=2$ split by split.

The second search maximizes $U(E)$, the same average as $F$ over intersections left by these two reductions. The empty intersection always remains. A true violation for an edge list requires $U(E)>2$. Deletion bounds the true pivot average and the explicit equality determines $B$ itself on the second family.

## Search and verification

Each run uses random transpositions and directed insertions below the first edge. Half the unrestricted restarts begin with a uniform order. For each other restart, the program draws an order on $C_{11}$ with first edges 0 and 1 until it measures $F=2$. It subdivides edge 10, preserves the old relative order, inserts the new labels below the first two, and randomly reflects the enlarged cycle. Additional restarts fix the second edge at each distance $d=1,\ldots,(n-1)/2$. Reflection around edge 0 covers the opposite direction.

Each restart proposes 128 random moves. It accepts ties and improvements, with a one-in-eight chance of accepting a worse move in the first half. It then tests every distinct transposition and insertion allowed by the fixed prefix, taking a best strict improvement until the whole neighborhood gives none. One objective breaks peak ties first by the next **distinct** average, then by the number of maximizing intersections. The other reverses those two tie-breakers. The logs give the terminal distribution for each objective and distance. Counts of distinct lists use the full labelled edge order within each run.

There are $4\cdot3^{n-2}$ ordered splits across the allowed intersections for $F$, giving 708,588 on $C_{13}$ and 6,377,292 on $C_{15}$. Each top endpoint has two possible sides, and each other vertex can also be in both copies. The C evaluator precomputes winners and pivots. It pairs each split with the split obtained by exchanging the copies. In bound mode it sums the contributions with two edged copies, then adds the edgeless-side formula in both orientations. Scaling every average by $2^n$ makes all comparisons integer comparisons. The Python witness command constructs $f$ directly, computes $P$ one vertex at a time and enumerates both orientations of every split.

### Exhaustive controls

**[Exact computation]** The first three rows exhaust every edge order with edge 0 first, testing $F$ both with and without the restriction on $I$. The $C_7$ and $C_9$ maxima agree with the accepted census of graphs of odd girth at least seven. The $C_{11}$ run exhausts the reduced objective $U$, taking the second edge at distances 1 through 5 and using reflection for the other orientation. [Control log](s7search/check.log) · [Small-graph certificates](S7graphs.md)

| Cycle | Edge orders evaluated | Largest $F$ | Largest $U$ |
|---|---:|---:|---:|
| $C_5$ | 24 | $9/4$ | $9/4$ |
| $C_7$ | 720 | $2$ | $63/32$ |
| $C_9$ | 40,320 | $2$ | $29/16$ |
| $C_{11}$ | 1,814,400 | — | $229/128$ |

The independent S7 calculation in t-920f518374, swarm entry 41462, proves the same forced equality as Lemma T and recovers $63/32$, $29/16$ and $229/128$ after also restricting to independent intersections.

On $C_5$, exhausting all 2,880 normalized edge/vertex order pairs gives a true maximum of $17/8$. The witness command below reproduces it at $I=\varnothing$, with upper bound $9/4$. On $C_9$, 128 random edge/vertex orders agreed with alpha2_check.py on all 65,536 raw split sums and all 128 maximizing values and masks. Definition-level Python checks also cover the bound term on each split, both pattern reductions, multiplicities and second-largest distinct values. On each target cycle, eight further random rules passed six direct split-sum checks apiece. [Control and witness output](s7search/check.log)

## Replay

Run these commands from the directory containing this note. They use Python 3 and a C11 compiler supporting GCC or Clang population counts. The driver builds its shared library in a temporary directory. The recorded machine used Python 3.12.3, GCC 13.3.0 and one AMD EPYC 7R13 core per process. All search decisions are seeded and use integers. CPU times vary by machine.

~~~sh
python3 -B s7search/search.py check --eleven
python3 -B s7search/search.py search 13 --restarts 768 --per-distance 96 --steps 128 --seed 530013
python3 -B s7search/search.py search 15 --restarts 256 --per-distance 48 --steps 128 --seed 530015
python3 -B s7search/search.py search 13 --residual --restarts 384 --per-distance 64 --steps 128 --seed 730013
python3 -B s7search/search.py search 15 --residual --restarts 256 --per-distance 48 --steps 128 --seed 730015
~~~

The control command picks up a sibling alpha2_check.py automatically. For a separate checkout, pass its file path with --reference. The cross-check used the source from t-20fcb0df8f at commit 178f803e, SHA-256 04539ffe3676d6b6af63ee35b556889a4912e56501d2b4b6daf409df89bff363. An isolated checkout also checks the recorded digest of all 65,536 canonical raw sums. An explicit vertex-order replay uses only the Python standard library.

~~~sh
python3 -B s7search/search.py witness --edges 0,1,2,4,3 --vertices 0,1,2,3,4 --intersection 0
~~~

For the motivating Sidon problem, Phal and Gemini proved an upper coefficient strictly below 1. Bailleul and Riblet obtained the lower coefficient $1/(3\sqrt 3)$. The October 2026 sidon-palomar report gives the earliest proof of $2/(3\sqrt3)$ in the supplied sources, and Park independently obtained that coefficient. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
