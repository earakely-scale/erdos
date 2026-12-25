# MOBTERM_LK15: the degree cap T1(10) does not by itself exclude L = 10 on the k = 11 Möbius core

Erdős #530, BOUND P9az (t-699ffabadd). This note answers a sharpened, host-independent form of [MOBTERM_LK8 §3](MOBTERM_LK8.md) item 2 [open]. Let $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` ($|X|=2473$, $D=191$), with $G[X]$ its 2,583 designated edges. Call a pair $\{a,b\}\subseteq X$ *loaded* in a graph $H$ on $X$ if it lies in $\ge T_4(10)=1600$ additive four-sets on $X$ ($a+b=c+d$ or $a+d=b+c$) that contain no $H$-edge. The question: **is there $H\supseteq G[X]$ with $\Delta(H)\le 9=T_1(10)-1$ and no loaded pair?** Any $L=10$ run that ends with $X\subseteq U$ and no stored triples has this property for its final graph on $X$. Notation is that of MOBTERM_LK3–8. [Script](mobterm_lk15.py) · [Run log](mobterm_lk15.log) · [Edge list of $H\setminus G[X]$](mobterm_lk15_H.txt)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (route a): yes, even with $\Delta(H)\le6$.** The file `mobterm_lk15_H.txt` lists 2,916 pairs of $X$. Let $H=G[X]$ plus these pairs (5,499 edges). Then $\Delta(H)=9$, and every pair of $X$ lies in at most 1,599 $H$-edge-free four-sets on $X$. So the necessary condition holds. The obstruction LK8 found at $L=10$ comes from the *order* in which `refine`'s rule 4 adds edges, one heavy pair at a time. It is not an obstruction for every possible final graph. **[exact computation + paper proof]**

## 1. Why checking the 5,490 heavy pairs suffices [paper proof]

The load of a pair in $H$ (the number of $H$-edge-free four-sets on $X$ through it) can only go down as edges are added. Its value at $H=\emptyset$ is the full four-set count `mobterm_lk2.exact_pair_load`. `mobterm_lk3.heavy_pairs(…, T4)` lists the pairs where that count is $\ge T_4$; at $L=10$ there are 5,490 of them. Every other pair has load $<T_4$ in every $H$. An $H$-edge has load 0, since every four-set through it contains it. So "no loaded pair" is equivalent to "each of the 5,490 heavy pairs has $H$-load $\le1599$". Part V checks exactly this.

## 2. Verification (Part V) [exact computation]

Part V does not use the search. It reads the edge file and asserts the following:

- The 2,916 pairs are distinct pairs of $X$, none of them in $G[X]$, so $H\supseteq G[X]$.
- $\Delta(H)\le 9$. Degree histogram on $X$: 1,151 sites of degree 2, 175 of 3, 212 of 4, 150 of 5, 91 of 6, 69 of 7, 81 of 8, 544 of 9.
- It recomputes the $H$-edge-free four-set load of all 5,490 heavy pairs with `mobterm_lk8.edge_free_pool`, using $H$ as the adjacency. The maximum is **1,599 < 1600**.
- It recounts 41 evenly spaced heavy pairs with the plain enumerator `mobterm_lk3.edge_free_pair_load`. All agree.

## 3. How H was found (Part S) [exact computation]

Part S starts from LK8's pool: the 6,226,269 $G[X]$-edge-free four-sets through the heavy pairs, with 2,493,113 distinct pairs inside them. After $G[X]$, 4,639 heavy pairs have load $\ge T_4$, and their total excess $\sum_p(\text{load}(p)-1599)^+$ is 729,150. A lazy greedy then repeatedly adds the pair that reduces this excess the most, among pairs whose two ends both have degree $<9$. (Each four-set it kills lowers every loaded pair in it by one. A loaded pair that is itself added loses its whole excess.) The greedy stops when nothing is loaded. It adds 2,916 edges. Part S asserts that the result is byte-identical to the edge file, so the file is reproducible. It is a heuristic: nothing here claims 2,916 is the minimum.

For comparison, rule 4's own order (LK8 §2, rule 1 ignored) adds only the loaded pair itself each time. That order needs 1,688 edges but reaches degree 30. The greedy uses more edges but spreads them out, and mostly picks pairs **inside** the four-sets rather than the loaded pairs themselves. Of the 2,916 extra edges, 832 are heavy pairs and **2,084 are not**. They use 80 distinct differences, mostly $3D$ (324), $9D$ (318), $4D$ (289), $18D$ (256), $5D$ (238) and $6D$ (195). **[exact computation]**

**Lower caps.** The same greedy with cap 6 also succeeds. It adds 3,332 edges, and the result is `mobterm_lk15_H_cap6.txt`, rebuilt by Part S and verified by Part V exactly like the cap-9 file. That $H$ has 5,915 edges and degree histogram 468×2, 221×3, 169×4, 135×5, 1,480×6. Its heavy-pair loads are at most 1,599, with 41 of them recounted. Of its extra edges, 781 are heavy pairs and 2,551 are not, and none carries a relation key. So even $\Delta(H)\le6$ is possible, two more than $\Delta(G[X])=4$. With cap 5 the greedy gets stuck with 97 loaded pairs (max load 1,759), and with cap 4 with 461 (max load 1,825). Those two runs were done during development and are not in the log. Since the greedy is only a heuristic, this does **not** show that $\Delta\le5$ is impossible. **[exact computation]** for cap 6; the minimum $\Delta\in\{4,5,6\}$ is **[open]**. ($\Delta\ge4$ holds trivially, since $H\supseteq G[X]$.)

## 4. What this leaves [open]

- **Realisability by `refine`.** None of the 2,916 extra edges carries a relation key (sum 0 or 5, difference 1 or $D$; `mobterm.relation`), and 2,084 of them are not heavy pairs. Rule 4 queries only pairs whose live load is $\ge T_4$, and loads only fall. So a non-heavy pair can never be queried by rule 4 on $X$ [paper proof], and such an edge would have to be supplied in some other way: as a designated (Yes-class) edge of a host, all of whose classes are $T_4$ edges sharing one relation key (MOBTERM_LK §1), or by a rule-2/3 query on a stored triple. Whether some host at $L=10$ realises this $H$, or any $H$ with these properties, is **[open]**. This note shows only that the degree cap $T_1(10)$ does not, on its own, rule out such a host. *Update:* [MOBTERM_LK18](MOBTERM_LK18.md) shows that on the MOBTERM_LK hosts only $G[X]$ edges and heavy pairs can be added inside $X$, and that no such $H$ has $\Delta\le9$ and no loaded pair (LP certificate), so no $L=10$ run there ends with $X\subseteq U$.
- Minimum number of extra edges, and the minimum $\Delta$ achievable (route c), are not certified. **[open]** *Update:* [MOBTERM_LK19](MOBTERM_LK19.md) rules out $\Delta\le4$ with an integer Farkas certificate of the union-bound covering LP, so the minimum $\Delta$ is 5 or 6; whether it is 5 remains **[open]**.
- The question of the ν/τ of the L=11 host (P9aw/P9ax/P9ay), minimality at L=11 (P9au) and following the failed L=10 run after the removal (LK8 item 1) are out of scope.

No Lean changes. Imported modules (`ep2`, `mobterm`, `mobterm_lk`, `mobterm_lk2`, `mobterm_lk3`, `mobterm_lk4`, `mobterm_lk8`, `reach_fastrefine`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk15.py > /tmp/mobterm_lk15.log
cmp /tmp/mobterm_lk15.log mobterm_lk15.log
```

The run takes about 8 min (481 s measured, 4 cores shared) at 2.4 GB peak RSS, well within 30 min. Time and RSS go to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
