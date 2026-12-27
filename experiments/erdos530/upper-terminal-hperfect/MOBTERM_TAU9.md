# MOBTERM_TAU9 — every odd square Möbius grid satisfies (M)

Erdős #530, BOUND P9bk, t-49e89c786b · [TAU8 §4](MOBTERM_TAU8.md) · [Script](mobterm_tau9.py) · [Log](mobterm_tau9.log)

**Outcome (b) [paper proof].** For odd $k\ge11$ no set satisfies the hypotheses of Lemma M°°°. Omit the outer rows and the columns of two nearby hits on the middle row. One site disappears and two others merge. For the small grids a detour through three vertices gives a paper proof as well.

**Theorem (M) [paper proof].** For every odd $k\ge3$ and every set $T$ of at most $k-2$ sites in $H=M(k,k)$, $H-T$ contains a subdivision of $K_4$ in which the four triangles all lift to odd cycles.

## 1. Reduction to the middle row [paper proof]

Write $k=2m+1$. The sites are $(r,c)$ with $0\le r,c<k$. In addition to the grid edges there are closure edges $(r,k-1)(k-1-r,0)$. A cycle is odd exactly when it uses an odd number of closure edges, by the colouring $r+c\bmod 2$. The strip shift advances one column, using the closure edge at the seam. It is an automorphism, acts cyclically on the columns and runs through all $2k$ sites of each mirror pair of rows $\{r,k-1-r\}$, $0\le r<m$.

Enlarge $T$ to size $k-2$ and induct on odd $k$. There are at least two free rows and two free columns. By [TAU6, Lemma F](MOBTERM_TAU6.md) and [TAU7, Lemma 1](MOBTERM_TAU7.md) we may assume that every mirror pair is hit and that

> **(C)** Every two cyclically consecutive columns include at least one hit column.

Indeed, a free mirror pair gives the cycle on those rows with two free columns as crossing paths. Two consecutive free columns shift to the boundary columns and give the other construction in Lemma F. This also proves the base $k=3$, since a single site cannot satisfy (C).

For $k\ge5$ use [TAU8, Lemma R](MOBTERM_TAU8.md) with $j=1$. Omitting one mirror pair and two columns gives a subdivision of $M(k-2,k-2)$ along the retained lines. Map a hit at a retained intersection to its small vertex, a hit inside a subdivided edge to either endpoint, and discard unused hits. If the image has at most $k-4$ sites, induction supplies a witness in the smaller grid. Its lift avoids $T$ because each hit edge has a forbidden endpoint. The lifted cycles retain their closure counts and hence their parities.

If a mirror pair has two hits, omit that pair and the columns of those hits (add any second column if necessary). Both hits disappear at omitted intersections. Thus only $Q_k$ remains, with one hit on each mirror pair, $m-1$ hits on row $m$, and (C).

**Short gap.** Suppose two middle hits have columns $a,b$ with $b-a\equiv 1$ or $2\bmod k$. Omit rows $0,k-1$ and columns $a,b$. The entire outer pair is unused, including its hit, since all vertical paths run between retained rows. The middle row forms a cycle since the closure fixes its row index.

* At gap one the two hits lie inside the same subdivided edge. Choose the same endpoint for both.
* At gap two the intervening column is retained. Map both hits to that common endpoint.

Thus the image size is at most $(k-2)-1-1=k-4$. For $m\ge5$, spacing all $m-1$ middle hits at least three apart would require $3(m-1)>2m+1$ columns. This proves that **every** $T\in Q_k$ for $k\ge11$ admits Lemma R, even without using (C).

## 2. A detour for the remaining cases [paper proof]

Assume there is no short gap. For each $1\le r<m$, shift the hit of pair $r$ to $(r,1)$. In these coordinates try to replace
$$
(r,0),(r,1),(r,2)
\quad\text{by}\quad
(r,0),(r-1,0),(r-1,1),(r-1,2),(r,2).
$$
If the three new sites are free, this repairs the cycle consisting of row $r$, a closure edge, row $k-1-r$ and the other closure edge. The detour lies strictly outside the band between those rows. Choose any two free columns $c<d$ and join the two rows vertically in each. These paths miss the detour and their interiors miss the cycle. Their ends alternate on the cycle, so the six paths form a subdivision of $K_4$. Each triangle uses one vertical path and one of the two cycle arcs between its ends, hence exactly one closure edge. This proves (M) in this case.

If every detour fails, the hit of pair $r-1$ lies among the three new sites in the coordinates for pair $r$. Therefore **in the original coordinates** the hit columns of successive pairs differ by $0$ or $\pm1$ cyclically. They form a walk of $m-1$ steps, contained in a block of at most $m$ columns (lift the steps to integers and take the range). The complement contains $m+1$ consecutive columns with only middle hits possible. If $m\ge3$, take four of them in order. Covering the three consecutive edges of this four-vertex path needs two hits at distance at most two. No single vertex covers all three edges, and the two extreme vertices alone miss the central edge. This contradicts the spacing.

**The case $k=5$.** Normalize the hit of pair 1 to $(1,1)$. A blocked detour puts the outer hit in row 0 at column 0, 1 or 2. Column 1 is impossible since two hit columns cannot cover the five-cycle. By (C) the outer and middle hit columns are respectively $(0,3)$ or $(2,4)$. In either case write the free columns as $d\in\{0,2\}$ and $e\in\{3,4\}$. Detour *inward* instead. In site numbers $5r+c$ take the cycle
$$
5,10,11,12,7,8,9,15,16,17,18,19,5
$$
and the two paths $(10+d,15+d)$ and $(5+e,10+e,15+e)$. They avoid all three hits, have alternating ends and meet the cycle only at those ends. Each triangle uses exactly one of the closures $9$–$15$ and $19$–$5$. This completes the induction. $\square$

**Lean (P9cs):** the outward detour for every odd $k$ and the two inward $k=5$ subdivisions are Lean-checked in [`ErdosSwarm/Erdos530MobiusDetour.lean`](../../../ErdosSwarm/Erdos530MobiusDetour.lean); (M) itself is not.

**Lean:** [`Erdos530MobiusHits`](../../../ErdosSwarm/Erdos530MobiusHits.lean) checks the column counting of §§1–2 (the short gap for $m\ge5$, the walk of blocked detours for $m\ge3$, and the two cases at $k=5$). The other graph steps and (M) itself remain on paper.

**Lean (P9cy):** the two uses of Lemma R in §1 are Lean-checked in [`ErdosSwarm/Erdos530MobiusReduce.lean`](../../../ErdosSwarm/Erdos530MobiusReduce.lean), given (M) for $k-2$: `hasOddK4_of_double` (two hits on one mirror pair) and `hasOddK4_of_middle_gap` (a short gap on the middle row, also across the seam). (M) itself is still on paper.

**Lean (P9cw):** [`Erdos530MobiusCases`](../../../ErdosSwarm/Erdos530MobiusCases.lean) checks the case split of §§1–2, i.e. which construction applies to $T$; (M) itself is not yet formalised.

**Lean (P9da):** [`Erdos530MobiusDetourCases`](../../../ErdosSwarm/Erdos530MobiusDetourCases.lean) checks the detour cases of §2 with the hits in original coordinates, moving them by the strip shift: `hasOddK4_of_far` (the columns of the hits of two successive mirror pairs differ by more than one cyclically) and `hasOddK4_of_five` (the three-hit family left over at $k=5$). (M) itself is still on paper.

## 3. Consequence for the full square host [paper proof]

[`HasOddK4.route` and `hasInducedOddK4_of_card_le`](../../../ErdosSwarm/Erdos530MobiusRoute.lean) formalise the transfer from (M) to a surviving induced subdivision in Lean.

Let $G[X]$ be an induced subdivision of $M(k,k)$ with every edge routed by an odd path of length at least three, as in [EP4](EP4.md). The minimum number of vertex deletions needed to make this graph h-perfect is
$$\tau_{\rm nhp}(G[X])=k-1.$$

Given at most $k-2$ deleted vertices, put each deleted grid site in $T$ and charge each deleted route interior to one endpoint. The witness from (M) avoids all charged sites, so its routed copy survives. It is induced on its vertex set since unused routes have internal vertices outside the copy and no direct edge joins their ends. The faces remain odd and every branch path has length at least three. Thus [EP3C §2](EP3C.md) certifies a non-h-perfect induced subgraph (the exception requires two length-one paths). This proves the lower bound by heredity. For the matching upper bound, the graph is triangle-free and [MOBTERM_TAU §4](MOBTERM_TAU.md) applies by cutting $k-1$ closure paths.

This settles the deletion number for the square hosts studied in the [#530 refinement programme](BOUND.md). The Sidon subset bound of Phal and Gemini, *An Upper Bound Below $\sqrt N$ for Guaranteed Sidon Subsets of $N$-Element Sets*, is unchanged.

**Lean (P9de):** [`Erdos530MobiusNotHPerfect`](../../../ErdosSwarm/Erdos530MobiusNotHPerfect.lean) checks the lower-bound step: if a graph keeps an odd-face $K_4$ after any $n$ deletions, its routed host is not h-perfect after any $n$ deletions (`not_hPerfect_routed_of_card_le`). With (M), $n=k-2$, this gives $\tau_{\rm nhp}\ge k-1$. (M) for general odd $k$ and the upper bound $\tau_{\rm nhp}\le k-1$ stay on paper.

## 4. Checks of the construction [exact computation]

The script fixes the outer hit at site 0. Each orbit under powers of the strip shift has exactly one such representative and size $2k$. It enumerates the middle sets and all other pair hits, filtering by (C) with TAU7. For a short gap it checks the subdivision with TAU8 and computes the image of each representative.

For every spaced middle set it checks that **no** Lemma R reduction is possible. With $j$ pairs omitted, the $m-j$ kept pairs contribute distinct images off the middle, since even a closure edge stays in its own pair. The middle cycle depends only on the retained columns. For every $1\le j<m$ and every choice of $2j$ omitted columns the script minimizes the middle image using TAU8 and checks that its size plus $m-j$ exceeds $k-2j-2$. This identifies the TAU8 leftovers independently of a count comparison.

For each remaining orbit the script constructs the six paths, checks simplicity, calls `ep2.verify_k4` and checks avoidance of $T$. Then `mobterm_tau7.replay` verifies every shifted copy against the shifted hits.

| $k$ | $Q_k$ orbits | short gap | remaining | outward by $r=1,2,\dots$ | inward | shifted witnesses checked |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 12 | 0 | 12 | 10 | 2 | 120 |
| 7 | 912 | 600 | 312 | 276, 36 | 0 | 4,368 |
| 9 | 93,280 | 90,208 | 3,072 | 2,816, 248, 8 | 0 | 55,296 |

At $k=11$ all 330 middle patterns admit the merge. The first qualifying ordered pair in lexicographic order has gap one in 195 cases and gap two in 135. The proof covers every placement of the other hits.

## Reproduce

From the repository root, with the NumPy and SciPy dependencies of TAU7 available, run

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB mobterm_tau9.py | cmp - mobterm_tau9.log
```

Measured wall time was 3.65 s with peak RSS 66,208 KiB. The script rejects disabled assertions. It imports `ep2.py`, `mobterm_tau7.py` and `mobterm_tau8.py` unchanged. No Lean files changed.
