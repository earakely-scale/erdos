# The rank bound on eight vertices at odd girth five

For a triangle-free graph $H$, let $G=\overline H$. Retain each vertex independently with probability $\pi_v$. On a nonempty retained set $X$, a generic maximum-cardinality rule $f$ takes the $H$-edge of greatest endpoint-weight sum if $H[X]$ contains an edge, and the highest-weight vertex otherwise. Put $f(\varnothing)=\varnothing$. Let $\gamma_v$ be the probability of selecting $v$ when it is forced present. The rank inequality for this rule is

$$
S_f(\pi)=\sum_{v\in V}\pi_v(2-\pi_v)\gamma_v^2\le 2
\qquad (\pi\in[0,1]^8).
$$

At full retention the two endpoints of $f(V)$ each contribute one, so the bound is attained by every generic rule in this census.

**[exact computation]** The rank inequality holds on the entire retention cube for every generic maximum-cardinality rule on the complements of all 104 eight-vertex graphs of odd girth five. The census covers **5,190,724 rule classes** and **11,529,051 labelled rules**, summed over one labelling of each graph. Across the classes, 5,190,652 completed the seven-axis grid check and 72 used the unrestricted midpoint fallback. The successful trees used 9,596,433 terminal boxes and reached depth 6. The recorded graph runs used 0.89 core-hours. [Per-graph certificates](logs/girth5_exact.log)

**[exact computation]** Cutting all eight coordinates at their midpoints gives one 256-box grid for the entire census. A fixed-grid pass refines to it. For each fallback the checker verifies that every cut was a coordinate midpoint or checks this grid directly. The full grid is invariant under vertex relabelling. Together with the obstruction below, all eight axes are necessary and sufficient among grids that cut each chosen axis once at its midpoint. [Graphwise counts of classes passing the full grid](logs/girth5_exact.log)

**[proved from the computation]** Every eight-vertex graph $G$ with $\alpha(G)=2$ now satisfies the rank inequality for every randomized maximum-cardinality rule. Its complement is triangle-free. The bipartite case follows from the clique-swap lemma, and the three graphs of odd girth seven are covered by the accepted split-average certificates. For each fixed positive retention vector, the marginal vectors $p_v=\pi_v\gamma_v$ form the convex hull of finitely many deterministic marginal vectors. Each vertex has a generic exposing functional, and its maximum is attained by a rule of the type enumerated here. Adding a constant to all vertex weights preserves comparisons among equal-size choices. Convexity of $\sum_v(2-\pi_v)p_v^2/\pi_v$ gives the inequality throughout the polytope. For a fixed rule, continuity of the forced-choice form extends it to zero retentions. [Clique-swap lemma](NOTES.md#2-lemma-c-cliques-of-g-split-by-split-proved) · [Odd-girth-seven certificates and marginal-polytope reduction](S7graphs.md)

## Enumerating the rules

**[proved]** Each generic rule determines the order of the two endpoints of every nonedge of $H$ by its winner on that pair. Conversely, every orientation of these comparisons produced by a strict weight vector occurs among the $8!$ total vertex orders. The program groups orders with the same nonedge comparisons, takes the transitive closure $P$, and uses one representative of each orientation orbit under $\operatorname{Aut}(H)$. On singletons and on edgeless retained sets, $P$ already determines the winner. [Enumerator](girth5_exact.py)

**[proved]** For two disjoint $H$-edges consider their four-vertex union $Y$. An edge $e$ dominates an edge $d$ if a bijection from the endpoints of $d$ to those of $e$ moves each endpoint weakly upward in $P$ and at least one strictly upward. Its weight is then strictly larger. Incident edges are comparable this way because their opposite endpoints form a nonedge of the triangle-free graph. Thus the undominated edges in $H[Y]$ are pairwise disjoint, and there are at most two. Keep the binary sum comparison precisely when two survive.

These comparisons and $P$ determine the full winner table. If two vectors with the recorded signs had different winning edges on $X$, those edges would still win for their respective vectors on their union. For incident winners the comparison is fixed by $P$. For disjoint winners both would have survived on their four-vertex union, where their comparison was recorded. Conversely, reversing a feasible recorded sign changes the winner on that particular union. This identifies the cells to count without distinguishing irrelevant edge-order comparisons.

**[proved]** The search enforces the cover relations of $P$ and visits both signs of each binary comparison. Each choice is a strict homogeneous inequality with integer coefficients. An explicit positive integer witness verifies a feasible branch. The initial witness pool uses 128 decreasing generic weight vectors on every linear extension of $P$. Binary perturbations after integer scaling preserve all strict inequalities and distinguish all subset sums.

Two exact tests prune branches. First, subtract the smallest weight and express the weight vector as the sum of its positive successive gaps times the indicators of proper prefixes of its decreasing order. All comparison rows have coordinate sum zero. If two or three chosen rows sum to a nonpositive value on every prefix of every linear extension of $P$, they cannot all be strictly positive. Second, the accepted phase-I solver verifies its proposed integer point or a positive integer combination of active rows that is componentwise nonpositive. A verified obstruction may be reused on a branch containing the same rows. If a numerical proposal fails verification, the accepted rational simplex decides the branch. The surviving integer witness determines the winner on every retained set. [Phase-I solver and certificate checks](../linegraph/enum_star.py)

**[proved]** For each orientation representative the search keeps the least full winner table under its stabilizer. Two distinct orientation orbits give distinct rule orbits because a rule reveals its nonedge comparisons. If $b$ automorphisms in the stabilizer fix the table, its labelled multiplicity is $|\operatorname{Aut}(H)|/b$. For example, on $H=2K_2$ the four orbit sizes are 2, 4, 4 and 8. One can check all 18 labelled rules directly. In a fixed vertex order the only unresolved sum comparison could be the outer pair against the middle pair. The first and last weight gaps decide it, and permuting each of $(8,4,2,1)$ and $(8,7,5,1)$ realizes both gap orders.

## Certifying the retention cube

**[proved]** In the degree-two Bernstein basis the factor $\pi_v(2-\pi_v)$ has coefficients $(0,1,1)$. On the other seven coordinates the coefficients of $\gamma_v^2$ are averages of the two forced-choice indicators' product over splits with a given ternary pattern. The checker uses the accepted unordered split groups. It caches each vertex contribution by its complete forced-choice table and sums the eight contributions. The common denominator is 256. Each scaled contribution is at most 256 and the sum is at most 2,048, so all stored root coefficients fit in an unsigned 16-bit integer. Subsequent subdivision uses Python integers. [Two-copy formula and subdivision proof](girth5.md#what-is-certified)

A nonnegative slack tensor certifies its box. A midpoint cut acts on a three-entry line by the accepted de Casteljau operation. Every child of an entirely nonnegative line is nonnegative. The sparse traversal can therefore track just the potentially negative child entries, evaluating any neighbouring coefficient needed for choosing the next axis from its exact parent line. It uses the same most-negative index, tie order and axis choice as the full tensor traversal. A successful tree using axes $1,\ldots,7$ at most once per path certifies all 128 boxes of that fixed grid by refinement. If the fixed attempt cannot finish within depth six, the reference checker tries unrestricted axes to depth six and checks any violating corner by direct evaluation. The log counts terminal boxes of each successful tree, including one for a root certificate. For every adaptive rule the separate trace records its weights and each split as a parent path and a coordinate. In a path, side 0 means the lower half and side 1 the upper half. All unlisted children are terminal boxes. [Adaptive rule certificates](logs/girth5_exact_fallbacks.log) [Reference midpoint checker](girth5.py) · [Sparse traversal](girth5_exact.py)

**[exact computation]** Graph 405, with graph6 code <code>G@Umf?</code>, distinguishes a common-grid failure from a rank violation. The generic weights $(7,1,6,4,12,5,17,19)$ yield a slack coefficient $-1/512$ at ternary index 3202 after the lower cuts on axes 3 and 7, the upper cut on axis 5, and the lower cuts on 6 and 2. Its indices on both unused allowed axes are endpoints, so further cuts of the 128-box grid preserve it on a descendant. A single midpoint cut on axis 0 certifies the inequality on both halves. The seven earlier generic witnesses exclude each of the grids omitting an axis in $1,\ldots,7$. Hence every choice of seven coordinate midplanes fails on some generic rule in the canonical labellings. A coarser common certificate would pass on its seven-axis refinements by positivity of midpoint subdivision. [Earlier omission witnesses](girth5.md#the-common-subdivision) · [Exact replay](logs/girth5_exact_validation.log)

## Census and replay

**[projection]** Before the exhaustive runs, 16 orientation orbits were chosen uniformly without replacement on each graph. The search exhausted all rules over each sampled orbit, applied the stabilizer correction, and multiplied the sample means by the total number of orientation orbits. A separate sample of 16 generic rules per graph timed the Bernstein checks. The pilot and the random-table containment run each initialize their generator with 530 plus the census index. The graphwise estimates summed to 5,343,521 classes, 11,693,169 labelled rules and 4.90 core-hours with the initial implementation. Of those, 3.26 core-hours were attributed to certification. The task thread records the projection at entry 48632. The run schedule followed projected cost. The checker subsequently gained cached vertex contributions and sparse midpoint traversal. [Per-graph pilot counts and timings](logs/girth5_exact_projection.log)

**[exact computation]** The graph $C_5\sqcup 3K_1$ reproduces the independent census of 612 classes and 36,720 labelled rules. On every one of the 104 graphs, 1,000 fresh integer weight vectors yielded tables in the enumerated symmetry classes, for 104,000 containment checks. The unrestricted full-order control independently compared the entire sets of labelled tables on all 21 triangle-free graphs of orders four and five. With fixed descending weights it decided the outer-pair versus middle-pair comparison on each quartet by the exact simplex, then used all vertex permutations. The full reference arithmetic on graphs 398, 12 and 103 matched every scaled coefficient and the subdivision verdicts in all 4,259 classes. The graphwise SHA-256 digests agreed. For graph 311 the eight-coordinate and seven-coordinate root calculations also reproduced the same digest over all 165,369 classes. [Independent cycle-and-isolates enumeration](girth5.md#exhausting-one-graph) · [Validation and replay](logs/girth5_exact_validation.log)

The exact log identifies each graph by its index in the sorted eight-vertex triangle-free census and by its graph6 code. The SHA-256 for a graph processes canonical tables in orientation and sign-search order. For each table it hashes the 256 winner bytes, four little-endian 32-bit integers (orbit size, adaptive indicator, split count, maximum depth), and the 6,561 scaled root coefficients as little-endian 16-bit integers. A replay regenerates the coefficient tensors and their subdivision trees. Different integer witnesses for the same winner table give the same digest. CPU seconds in the table include the containment checks and the per-graph enumeration and certification after building the orientation orbits. [Full certificate log](logs/girth5_exact.log)

| Index | $H$ (graph6) | Automorphisms | Classes | Labelled rules | Adaptive classes | Terminal boxes | Depth | CPU s | Status |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 12 | <code>G??Ggo</code> | 60 | 612 | 36,720 | 0 | 895 | 1 | 2.30 | certified |
| 30 | <code>G??Gho</code> | 4 | 11,865 | 47,460 | 0 | 17,248 | 1 | 7.49 | certified |
| 35 | <code>G??Hho</code> | 8 | 4,850 | 38,800 | 0 | 8,401 | 2 | 20.83 | certified |
| 38 | <code>GG?Ggo</code> | 20 | 4,872 | 84,840 | 0 | 6,952 | 1 | 20.12 | certified |
| 44 | <code>G?Ci@c</code> | 2 | 43,691 | 87,382 | 0 | 62,510 | 1 | 12.74 | certified |
| 54 | <code>G??XQc</code> | 2 | 33,925 | 67,850 | 0 | 49,480 | 1 | 25.44 | certified |
| 57 | <code>G??Hio</code> | 2 | 34,537 | 69,074 | 0 | 49,695 | 1 | 25.29 | certified |
| 59 | <code>G?ChaK</code> | 2 | 31,688 | 63,376 | 0 | 54,571 | 2 | 10.37 | certified |
| 80 | <code>G??Gjo</code> | 4 | 14,201 | 56,804 | 0 | 20,672 | 1 | 11.25 | certified |
| 85 | <code>G??XrG</code> | 2 | 31,961 | 63,922 | 0 | 55,115 | 2 | 9.89 | certified |
| 87 | <code>G??Hjo</code> | 2 | 26,178 | 52,356 | 0 | 45,197 | 2 | 21.14 | certified |
| 90 | <code>G?D&#96;Qc</code> | 2 | 44,291 | 88,582 | 0 | 63,754 | 1 | 33.10 | certified |
| 91 | <code>G@CaYW</code> | 4 | 14,935 | 59,740 | 0 | 25,783 | 2 | 12.11 | certified |
| 93 | <code>G?CijO</code> | 2 | 33,390 | 66,780 | 0 | 66,534 | 3 | 12.44 | certified |
| 95 | <code>G?CaZ_</code> | 4 | 23,399 | 93,596 | 0 | 43,004 | 2 | 19.85 | certified |
| 97 | <code>G?KqZ_</code> | 8 | 5,188 | 41,504 | 0 | 11,257 | 3 | 16.11 | certified |
| 102 | <code>G??ZJo</code> | 8 | 6,707 | 53,656 | 0 | 14,846 | 3 | 35.49 | certified |
| 103 | <code>G??Jjo</code> | 12 | 3,032 | 36,384 | 0 | 5,717 | 4 | 11.83 | certified |
| 110 | <code>G_?Hho</code> | 8 | 16,519 | 115,224 | 0 | 27,733 | 2 | 6.35 | certified |
| 118 | <code>G@_IjG</code> | 2 | 71,917 | 143,834 | 0 | 121,992 | 2 | 59.96 | certified |
| 120 | <code>G?_ZJ_</code> | 2 | 74,521 | 149,042 | 0 | 125,801 | 2 | 28.52 | certified |
| 128 | <code>G?EBRg</code> | 2 | 59,830 | 119,660 | 0 | 100,981 | 2 | 51.01 | certified |
| 129 | <code>G?EBZg</code> | 4 | 18,912 | 75,648 | 0 | 35,251 | 4 | 7.55 | certified |
| 131 | <code>G?AJjo</code> | 6 | 12,469 | 74,814 | 0 | 23,605 | 4 | 61.41 | certified |
| 147 | <code>G?DkRc</code> | 2 | 53,370 | 106,740 | 0 | 119,214 | 4 | 50.66 | certified |
| 149 | <code>G?CmB_</code> | 2 | 90,474 | 180,948 | 0 | 127,917 | 1 | 72.17 | certified |
| 158 | <code>GG?Gko</code> | 4 | 34,368 | 119,780 | 0 | 48,929 | 1 | 10.98 | certified |
| 165 | <code>G?L?lC</code> | 1 | 135,505 | 135,505 | 0 | 194,863 | 1 | 43.81 | certified |
| 166 | <code>G?D@&#92;_</code> | 1 | 140,708 | 140,708 | 0 | 200,110 | 1 | 45.35 | certified |
| 171 | <code>G@P?&#124;W</code> | 2 | 50,299 | 100,598 | 0 | 87,611 | 2 | 42.39 | certified |
| 186 | <code>G?Ca[g</code> | 2 | 53,957 | 107,914 | 0 | 78,529 | 1 | 16.75 | certified |
| 189 | <code>G??iko</code> | 2 | 54,501 | 109,002 | 0 | 78,207 | 1 | 16.57 | certified |
| 194 | <code>G@Ca[W</code> | 4 | 26,727 | 106,908 | 0 | 45,587 | 2 | 9.59 | certified |
| 196 | <code>G?KqKS</code> | 4 | 28,307 | 113,228 | 0 | 49,039 | 2 | 24.34 | certified |
| 201 | <code>G?Cq&#92;O</code> | 1 | 113,145 | 113,145 | 0 | 193,623 | 2 | 39.89 | certified |
| 207 | <code>G?CiDc</code> | 2 | 56,969 | 113,938 | 0 | 81,686 | 1 | 18.27 | certified |
| 208 | <code>G?CiLc</code> | 1 | 93,472 | 93,472 | 0 | 161,466 | 2 | 32.69 | certified |
| 211 | <code>G??yTc</code> | 2 | 46,650 | 93,300 | 0 | 81,282 | 2 | 16.00 | certified |
| 219 | <code>G??ZLo</code> | 2 | 47,244 | 94,488 | 0 | 80,322 | 2 | 39.16 | certified |
| 220 | <code>G??Jlo</code> | 4 | 18,803 | 75,212 | 0 | 32,005 | 2 | 6.16 | certified |
| 223 | <code>GG?yso</code> | 4 | 28,369 | 113,476 | 0 | 48,195 | 2 | 10.98 | certified |
| 224 | <code>G@Oiko</code> | 2 | 65,228 | 130,456 | 0 | 131,217 | 3 | 48.66 | certified |
| 225 | <code>G@OZCK</code> | 4 | 39,723 | 158,892 | 0 | 74,749 | 2 | 15.87 | certified |
| 230 | <code>G?HZco</code> | 1 | 128,316 | 128,316 | 0 | 252,423 | 3 | 53.22 | certified |
| 235 | <code>G?LJdg</code> | 2 | 38,976 | 77,952 | 0 | 84,224 | 3 | 37.16 | certified |
| 262 | <code>G??XUc</code> | 2 | 44,941 | 89,882 | 0 | 66,156 | 1 | 13.96 | certified |
| 265 | <code>G??Hmo</code> | 2 | 45,988 | 91,976 | 0 | 65,998 | 1 | 37.55 | certified |
| 267 | <code>G?Che?</code> | 20 | 8,211 | 164,220 | 0 | 11,600 | 1 | 32.86 | certified |
| 268 | <code>G?CheC</code> | 4 | 35,719 | 142,876 | 0 | 50,564 | 1 | 12.38 | certified |
| 269 | <code>G?CheK</code> | 4 | 24,184 | 96,736 | 0 | 41,886 | 2 | 21.32 | certified |
| 294 | <code>G??Gno</code> | 12 | 5,244 | 62,928 | 0 | 7,682 | 1 | 20.82 | certified |
| 300 | <code>G??XvG</code> | 4 | 23,934 | 95,736 | 0 | 41,432 | 2 | 20.37 | certified |
| 302 | <code>G??Hno</code> | 4 | 16,611 | 66,444 | 0 | 28,930 | 2 | 15.07 | certified |
| 305 | <code>GAGHmG</code> | 1 | 156,127 | 156,127 | 0 | 224,588 | 1 | 55.42 | certified |
| 306 | <code>G?Oxu_</code> | 2 | 61,069 | 122,138 | 0 | 104,464 | 2 | 22.11 | certified |
| 307 | <code>G?HOvC</code> | 1 | 130,280 | 130,280 | 0 | 189,520 | 1 | 106.44 | certified |
| 308 | <code>G@Ca]W</code> | 2 | 49,097 | 98,194 | 0 | 84,675 | 3 | 42.23 | certified |
| 309 | <code>G?KRMG</code> | 1 | 154,005 | 154,005 | 0 | 219,137 | 1 | 43.82 | certified |
| 310 | <code>G?CrUW</code> | 1 | 111,196 | 111,196 | 0 | 223,874 | 3 | 37.38 | certified |
| 311 | <code>G?CjeG</code> | 1 | 165,369 | 165,369 | 0 | 301,247 | 2 | 53.73 | certified |
| 314 | <code>G?Cin?</code> | 2 | 80,834 | 161,668 | 0 | 114,969 | 1 | 63.58 | certified |
| 315 | <code>G?CinO</code> | 1 | 110,151 | 110,151 | 0 | 218,048 | 3 | 35.39 | certified |
| 318 | <code>G?Ca^_</code> | 2 | 68,741 | 137,482 | 0 | 126,370 | 2 | 57.98 | certified |
| 320 | <code>G?Kq^_</code> | 4 | 19,652 | 78,608 | 0 | 41,814 | 3 | 8.43 | certified |
| 323 | <code>G??ZvG</code> | 4 | 21,417 | 85,668 | 0 | 47,482 | 4 | 8.95 | certified |
| 327 | <code>G??ZNo</code> | 8 | 9,627 | 77,016 | 0 | 21,528 | 3 | 9.61 | certified |
| 328 | <code>G??Jno</code> | 6 | 8,474 | 50,844 | 0 | 15,981 | 4 | 42.28 | certified |
| 331 | <code>G@HYv?</code> | 8 | 11,865 | 94,920 | 0 | 25,372 | 4 | 62.17 | certified |
| 335 | <code>G_?zto</code> | 12 | 5,135 | 61,620 | 0 | 13,139 | 4 | 17.95 | certified |
| 336 | <code>GKCiSK</code> | 8 | 22,730 | 181,840 | 0 | 65,431 | 3 | 22.75 | certified |
| 339 | <code>G?&#96;zv_</code> | 12 | 3,019 | 36,228 | 0 | 8,331 | 5 | 15.52 | certified |
| 345 | <code>G?Ujd_</code> | 2 | 84,736 | 169,472 | 0 | 212,197 | 4 | 44.96 | certified |
| 346 | <code>G?NAdC</code> | 4 | 53,614 | 214,456 | 0 | 112,772 | 4 | 47.76 | certified |
| 353 | <code>G@PC&#124;W</code> | 4 | 23,151 | 92,604 | 0 | 45,212 | 4 | 10.26 | certified |
| 354 | <code>G@TclO</code> | 4 | 42,896 | 171,584 | 0 | 148,605 | 5 | 49.92 | certified |
| 357 | <code>G?Ptto</code> | 4 | 17,279 | 69,116 | 0 | 38,228 | 3 | 8.17 | certified |
| 359 | <code>GG?{uo</code> | 2 | 57,081 | 114,162 | 0 | 97,846 | 2 | 22.84 | certified |
| 360 | <code>G@OKnG</code> | 1 | 149,205 | 149,205 | 0 | 269,960 | 3 | 64.11 | certified |
| 361 | <code>G@HKmo</code> | 2 | 69,226 | 138,452 | 0 | 176,363 | 5 | 37.99 | certified |
| 362 | <code>G@DLMO</code> | 1 | 192,334 | 192,334 | 0 | 464,584 | 5 | 85.44 | certified |
| 363 | <code>G@@&#92;UO</code> | 2 | 94,175 | 188,350 | 0 | 134,029 | 1 | 37.08 | certified |
| 365 | <code>G?LTMO</code> | 8 | 25,751 | 206,008 | 0 | 80,983 | 5 | 16.79 | certified |
| 366 | <code>G?H&#92;eo</code> | 1 | 127,454 | 127,454 | 0 | 272,807 | 4 | 46.26 | certified |
| 367 | <code>G?DdU_</code> | 2 | 112,813 | 225,626 | 0 | 175,279 | 3 | 47.55 | certified |
| 368 | <code>G?DlU_</code> | 2 | 100,380 | 200,760 | 0 | 198,362 | 4 | 45.51 | certified |
| 370 | <code>G?LteO</code> | 4 | 39,958 | 159,832 | 0 | 106,767 | 5 | 22.61 | certified |
| 371 | <code>G?H[v_</code> | 2 | 67,230 | 134,460 | 0 | 159,029 | 5 | 63.56 | certified |
| 372 | <code>G?LLn_</code> | 2 | 39,119 | 78,238 | 0 | 96,575 | 5 | 38.12 | certified |
| 374 | <code>G@CmMO</code> | 4 | 47,038 | 188,152 | 0 | 95,640 | 3 | 41.34 | certified |
| 375 | <code>G@Ce]W</code> | 8 | 9,901 | 79,208 | 0 | 17,158 | 2 | 46.78 | certified |
| 379 | <code>G?KueW</code> | 4 | 32,450 | 129,800 | 0 | 79,111 | 4 | 30.41 | certified |
| 380 | <code>G?CnEg</code> | 2 | 77,996 | 155,992 | 0 | 149,451 | 3 | 67.73 | certified |
| 381 | <code>G?KUNG</code> | 2 | 69,413 | 138,826 | 0 | 99,978 | 1 | 56.94 | certified |
| 382 | <code>G?Cu^O</code> | 2 | 50,666 | 101,332 | 0 | 117,285 | 4 | 24.20 | certified |
| 384 | <code>G?CmnO</code> | 4 | 27,669 | 110,676 | 0 | 78,375 | 5 | 29.27 | certified |
| 386 | <code>G?CmF_</code> | 4 | 42,216 | 168,864 | 0 | 59,852 | 1 | 16.64 | certified |
| 387 | <code>G?CmN_</code> | 2 | 78,590 | 157,180 | 0 | 177,038 | 4 | 37.94 | certified |
| 388 | <code>G?Ce^_</code> | 8 | 15,494 | 123,952 | 0 | 40,235 | 4 | 15.91 | certified |
| 392 | <code>G?Ku^_</code> | 16 | 5,453 | 87,248 | 0 | 16,452 | 5 | 26.87 | certified |
| 397 | <code>G??^No</code> | 12 | 5,519 | 66,228 | 0 | 13,805 | 4 | 18.76 | certified |
| 398 | <code>G??Nno</code> | 48 | 615 | 29,520 | 0 | 1,250 | 3 | 3.37 | certified |
| 401 | <code>G?LuV_</code> | 2 | 55,031 | 110,062 | 0 | 158,222 | 5 | 32.25 | certified |
| 405 | <code>G@Umf?</code> | 16 | 10,084 | 161,264 | 72 | 42,493 | 6 | 11.30 | certified |
| 407 | <code>G?NNf_</code> | 16 | 3,966 | 63,456 | 0 | 12,080 | 5 | 15.31 | certified |

Run from this directory with Python 3, NumPy and SciPy. The following commands replay the pilot, three inexpensive complete cases with the full reference checker, and the entire census. Each completed graph emits one JSON record. Use `--graphs` with the remaining census indices to resume an interrupted run. The `count` command takes an arbitrary small triangle-free graph6 and enumerates its rules and multiplicities.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -IB girth5_exact.py project
python3 -IB girth5_exact.py control
python3 -IB girth5_exact.py exact --reference --graphs 398 12 103
python3 -IB girth5_exact.py exact
python3 -IB girth5_exact.py count --graph6 DLo
python3 -IB girth5_exact.py exact --show-fallbacks --graphs 405
```

To replay the fixed-grid obstruction, use the accepted code directly.

```python
from fractions import Fraction
import girth5 as g
from graphs import from_graph6

h = from_graph6("G@Umf?")
w = (7, 1, 6, 4, 12, 5, 17, 19)
f = g.alpha.rule(h, w)
values = g.root_values(g.split_patterns(), f)
try:
    g.certify(values, Fraction(2), g.Statistics(), range(1, 8))
except g.InsufficientGrid as failure:
    print(failure)
else:
    raise AssertionError("expected the surviving negative coefficient")
stats = g.Statistics()
assert g.certify(values, Fraction(2), stats) is None
assert stats.locations == {(0, Fraction(1, 2)): 1}
```

The offline sources place this graph calculation in the Sidon-subset problem. Phal–Gemini give the upper coefficient $1-2^{-1{,}050{,}004}$. Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$. The October 2026 *sidon-palomar* report is the earliest proof of $2/(3\sqrt3)$ in the supplied collection, and Park also proves this coefficient. The present bound concerns the rank inequality for independent vertex retention. The literature comparison was limited to the supplied offline sources. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
