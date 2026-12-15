# S7 on every graph of odd girth at least seven through nine vertices

**[Exact computation]** For each of the three non-bipartite graphs on eight vertices and the 22 on nine vertices with odd girth at least seven, the largest split average of the bound $B$ defined below is **2**. The 22 include $C_9$. The calculation covers all 703,392,480 edge orders across these 25 graphs and every vertex order. It also checks $C_7$, the only smaller non-bipartite case. Even when the intersection avoids both endpoints of the first edge, each graph has an order and an intersection attaining 2 for $B$. The log gives those witnesses. [Exhaustive search log](logs/s7_graphs.log)

**[Proved from the computation]** Conjecture S7 therefore holds for every graph $H$ of odd girth at least seven on at most nine vertices and for every edge-first priority rule. On the complement $G$ this gives the rank inequality $\sum_v \rho_v\gamma_v^2\le 2$ at every independent retention vector, including for randomized maximum-cardinality rules. The finite certificate concerns the rank inequality. The unrestricted odd-girth conjecture remains open.

**Ten vertices:** [S7graphs10.md](S7graphs10.md) extends this search to all 136 graphs on ten vertices (max $B=2$ on each) [exact computation], with the same code raised to $n\le11$. **Eleven vertices:** [S7graphs11.md](S7graphs11.md) completes the 1062 graphs on eleven vertices with at most 16 edges (max $B=2$ on each) [exact computation]. The 32 graphs with 17–19 edges are not finished; their measured costs are given there.

## Splits and the edge-order bound [proved]

Order the edges of $H$, then its vertices. On $Y\subseteq V$, let $f(Y)$ be the first structure contained in $Y$, with $f(\varnothing)=\varnothing$. Put $P(Y)=\{v\mid v\in f(Y\cup\{v\})\}$. Fix disjoint sets $I,D$. For a split $S\subseteq D$, put $X=I\cup S$, $Y=I\cup(D\setminus S)$, $R=I\cup D$, and $K=P(X)\cap P(Y)\cap R$. S7 asks for $\sum_{S\subseteq D}|K|\le 2\cdot 2^{|D|}$. The definitions and the clique swap below are from task t-20fcb0df8f, §§0–2. The edge-order bound is the one used on cycles in t-920f518374, thread entry 41232.

**Locality.** For $v\in R$, the forced sets $X\cup\{v\}$ and $Y\cup\{v\}$ lie in $R$. Deleting everything outside $R$ from the graph and its priority lists preserves $K$. Thus only full-support patterns $R=V$ are needed on each induced graph.

**Bipartite induced graphs.** For any independent set $A$ of $H$, each selected structure meets $A$ at most once. Since $P(X)\cap X=f(X)$, at most two members of $K$ can lie in $A$. If there are two, one is $s\in X\setminus Y$ and the other is $t\in Y\setminus X$. Swap $s,t$ between the copies. The winner on $X+t$ contains $t$ and avoids $s$. It is still present after removing $s$, so it wins on the new first copy. The winner on $Y+s$ likewise contains $s$ and wins on the new second copy. The only candidates in $K\cap A$ after the swap are now $t,s$, and forcing each into the other copy returns $Y+s$ or $X+t$, respectively, whose winner excludes it. The image has zero members of $K\cap A$. Its two winners identify $t,s$, so the swap is injective. Pairing each count of two with a count of zero gives average at most one on $A$. Apply this to both parts of a bipartite graph.

**Eliminating vertex orders.** Suppose $H$ is non-bipartite and $X\cup Y=V$. The two copies cannot both be edgeless, since $X$ and $Y\setminus X$ would be independent sets partitioning $V$. If both contain edges, their pivots use only edge priorities, and set $B=|P(X)\cap P(Y)|=|K|$. If $X$ is edgeless, set
\[
 B=\mathbf{1}_{X\cap P(Y)\ne\varnothing}+|f(Y)\setminus X|.
\]
Indeed, $K\cap X\subseteq f(X)$ has size at most one, and $K\setminus X\subseteq f(Y)\setminus X$. Exchange the copies when $Y$ is edgeless. This gives $|K|\le B$ for every vertex order.

**First edge.** If $I$ meets the first edge $e$, one copy contains $e$, and its pivot set is exactly $e$. With two edged copies this gives $B\le2$. With the other copy $Z$ edgeless the bound is $\mathbf{1}_{Z\cap e\ne\varnothing}+|e\setminus Z|\le2$. Taking $I=V$ gives actual $|K|=B=2$ for every priority rule.

## Complete graph and order enumeration [proved]

A shortest odd cycle is induced, since a chord splits it into two shorter cycles, one odd. Through order nine the shortest odd cycle under consideration has length seven or nine. Start with $C_7$ and add up to two vertices, trying every neighbourhood at each addition. Discard a graph when a vertex has an odd closed walk of length at most five. Such a walk contains a triangle or a 5-cycle, and either cycle gives such a walk. Canonicalize after each addition and include $C_9$ separately. This gives every candidate, including disconnected graphs. Canonicalization uses the accepted graph search. [Canonical labelling](../search/graphs.py)

For a fixed first edge and $I$ disjoint from it, the search maximizes the split average over every permutation of the remaining edges. An edge prefix gives the following upper bound on the score of **every** completion.

1. If a set $Z$ contains a prefix edge, let $e$ be the first such edge. Then $P(Z)$ is exactly $e$ together with the exterior vertices joined to $Z$ by an edge earlier than $e$. Forcing an exterior vertex makes it pivotal precisely when an earlier edge becomes available.
2. If $H[Z]$ has edges and the prefix has yet to meet one, its eventual winner is some $e\in E(H[Z])$. Its possible pivots are contained in $e\cup(N(Z)\setminus Z)$, where $N(Z)$ is the union of the neighbourhoods of members of $Z$. Bound each split by maximizing the formula for $B$ over these candidate masks, allowing the two sides to choose their edges independently. For an edgeless side, only the other side needs a mask. Enlarging that mask preserves an upper bound, and the mask inside the edged side is always its candidate winning edge.
3. Sum the split bounds. The contribution is invariant under exchanging the copies, so fix one vertex of $D$ in the first copy and average over the resulting $2^{|D|-1}$ splits. Once the upper average is at most an average already attained by a complete order, all completions of this prefix are covered. If all split contributions are fixed, complete the prefix in any order and record its exact score. Otherwise branch on every unused edge. The implementation compares integers at a common denominator $2^n$. A resolved split or a split with upper bound zero needs no further updates.

Relabelling preserves every score. The driver enumerates adjacency-preserving vertex permutations and takes one representative of each orbit of $(I,e_{\rm first})$. Their orbits partition all $m2^{n-2}$ pairs with $I$ disjoint from the first edge. For each representative the search checks that the factorial sizes of its completed or bounded subtrees add to $(m-1)!$. In total there were 10,932 such representatives on eight and nine vertices and 815,507 visited edge prefixes. The log counts tails once per representative pattern. The table counts each edge list once per graph.

## Results [exact computation]

The columns give the graph6 code, edge count $m$, vertex automorphism group order, number of edge lists covered, number of edge-list orbits, maximum split average of $B$, and CPU seconds for the C search. The edge-list orbit count uses the permutation group **induced on edges**. For example, swapping two isolated vertices fixes every edge list. The first two rows are the $C_5$ control and the $C_7$ induction case.

| $n$ | graph6 | $m$ | Aut. order | Edge lists covered | Edge-list orbits | Max avg. $B$ | CPU s |
|---:|:---|---:|---:|---:|---:|---:|---:|
| 5 | <code>DLo</code> | 5 | 10 | 120 | 12 | 9/4 | 0.000836 |
| 7 | <code>F@Ue?</code> | 7 | 14 | 5,040 | 360 | 2 | 0.001011 |
| 8 | <code>G?Cib?</code> | 7 | 14 | 5,040 | 360 | 2 | 0.001443 |
| 8 | <code>G?Cif?</code> | 8 | 2 | 40,320 | 20,160 | 2 | 0.002714 |
| 8 | <code>G?Cmf?</code> | 9 | 4 | 362,880 | 90,720 | 2 | 0.003461 |
| 9 | <code>H??GhOo</code> | 7 | 28 | 5,040 | 360 | 2 | 0.002505 |
| 9 | <code>H??GhPo</code> | 8 | 2 | 40,320 | 20,160 | 2 | 0.006019 |
| 9 | <code>H??GjPo</code> | 9 | 4 | 362,880 | 90,720 | 2 | 0.007918 |
| 9 | <code>H_?GhOo</code> | 8 | 28 | 40,320 | 2,880 | 2 | 0.003055 |
| 9 | <code>H?Cic@`</code> | 9 | 2 | 362,880 | 181,440 | 2 | 0.008605 |
| 9 | <code>H??XQa`</code> | 9 | 2 | 362,880 | 181,440 | 2 | 0.009599 |
| 9 | <code>H??Haig</code> | 9 | 2 | 362,880 | 181,440 | 2 | 0.008474 |
| 9 | <code>H??GjQo</code> | 9 | 2 | 362,880 | 181,440 | 2 | 0.008048 |
| 9 | <code>H?CibAB</code> | 10 | 2 | 3,628,800 | 1,814,400 | 2 | 0.021520 |
| 9 | <code>H??ZBQQ</code> | 10 | 2 | 3,628,800 | 1,814,400 | 2 | 0.022581 |
| 9 | <code>H??GhRo</code> | 9 | 4 | 362,880 | 90,720 | 2 | 0.007948 |
| 9 | <code>H??HjbG</code> | 10 | 2 | 3,628,800 | 1,814,400 | 2 | 0.020099 |
| 9 | <code>H??GjRo</code> | 10 | 2 | 3,628,800 | 1,814,400 | 2 | 0.021711 |
| 9 | <code>HW?WqMW</code> | 12 | 8 | 479,001,600 | 59,875,200 | 2 | 0.078115 |
| 9 | <code>H@@KQa`</code> | 10 | 2 | 3,628,800 | 1,814,400 | 2 | 0.015690 |
| 9 | <code>H?LCIec</code> | 11 | 2 | 39,916,800 | 19,958,400 | 2 | 0.047121 |
| 9 | <code>H?CeAYo</code> | 10 | 4 | 3,628,800 | 907,200 | 2 | 0.010478 |
| 9 | <code>H@SaCME</code> | 11 | 4 | 39,916,800 | 9,979,200 | 2 | 0.034482 |
| 9 | <code>H?CidB?</code> | 9 | 18 | 362,880 | 20,160 | 2 | 0.003345 |
| 9 | <code>H??ZKr_</code> | 11 | 8 | 39,916,800 | 4,989,600 | 2 | 0.024639 |
| 9 | <code>H??HmRo</code> | 11 | 8 | 39,916,800 | 4,989,600 | 2 | 0.022369 |
| 9 | <code>H??GnRo</code> | 11 | 12 | 39,916,800 | 3,326,400 | 2 | 0.018937 |

On $C_5$, the bound attains $72/32=9/4$. There is also a violation for the actual pivot count. In graph6 `DLo` label the edges $(03,04,12,14,23)$ by $0,\ldots,4$. Edge order $(1,0,4,3,2)$, vertex order $(4,2,3,0,1)$ and $I=\varnothing$ give $\sum_S|K|=68$, hence average $17/8$.

The generator agreed graph by graph with the triangle-free augmentation in `alpha2_check.py`. On each of the 25 target graphs, $C_7$, and $C_5$, the reference functions `rule_from_orders` and `pivots` supplied 100 seeded abstract rules. For all 1,219,200 intersections across these rules, the C and Python sums agreed separately for $|K|$ and $B$. The C check also compares a partial-prefix upper bound with the completed score on each split. A separate Python loop over all $5!$ and $7!$ edge orders and all intersections reproduces the two control maxima directly. [Cross-check log](logs/s7_graphs_crosscheck.log)

## Rank inequality at arbitrary retentions [proved]

For two independent retentions with the same vector $\pi$, all orientations of $D$ have the same probability conditional on $(I,D)$. At each $v\in D$, the two orientations both have probability $\pi_v(1-\pi_v)$. The pattern result gives $\mathbb E|K|\le2$. If $\gamma_v$ is the chance that $v$ is picked when forced present and $\rho_v=\pi_v(2-\pi_v)$, both forced-choice events are independent of membership of $v$ in either copy. Independence of the two copies gives $\mathbb E|K|=\sum_v\rho_v\gamma_v^2$.

For fixed positive $\pi$, the marginal vectors $p_v=\pi_v\gamma_v$ of randomized maximum-cardinality rules form the convex hull of those of deterministic maximum-cardinality rules. At each vertex of this finite polytope choose an exposing linear functional with generic coefficients $a_v$. It is maximized by taking, for each retention set, a maximum-cardinality choice of largest $a$-weight. These are precisely choices that can be implemented by ordering edges by their endpoint-weight sums, then vertices by weight. Thus each polytope vertex satisfies the rank inequality. The function $\sum_v(2-\pi_v)p_v^2/\pi_v$ is convex, which gives the inequality throughout the hull. Zero retentions can be deleted by locality, or handled in the continuous form $\sum_v\rho_v\gamma_v^2$. [Marginal hull for maximum rules, §5](../NOTES.md)

## Reproduction

Run these commands in the folder containing this note with a C compiler supporting the GCC/Clang bit-count builtins and Python 3.10 or later. The search and the direct cross-check use only the standard libraries and the repository’s graph canonicalizer.

```sh
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o /tmp/s7-graphs
python3 -IB s7_graphs.py survey /tmp/s7-graphs
python3 -IB s7_graphs.py crosscheck /tmp/s7-graphs
```

To reproduce the reference comparison, append `--reference /path/to/alpha2_check.py` to the last command. The logged reference is from t-20fcb0df8f, commit `ae383330`, SHA-256 `04539ffe3676d6b6af63ee35b556889a4912e56501d2b4b6daf409df89bff363` for that file. The direct and reference comparisons produce the same digest for the split sums.

The background sources for Erdős #530 are Phal–Gemini’s upper bound (Formal Conjectures PR 8984), Bailleul–Riblet (arXiv:2605.03181), the *sidon-palomar* report dated 3 October 2026 (the earliest $2/(3\sqrt3)$ proof in the offline collection), and Park (Zenodo 10.5281/zenodo.24528338). The present graph calculation uses the swarm’s formulation of S7. The literature check was limited to the offline collection.
