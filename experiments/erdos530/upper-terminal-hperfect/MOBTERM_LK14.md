# MOBTERM_LK14 — both transversal routes to ν_nhp(H) stop at 20 for the L=11 host (Erdős #530, BOUND P9ay, t-334ea99f06)

Erdős #530, BOUND P9ay. This note follows up [MOBTERM_LK11 §4](MOBTERM_LK11.md) [open]. Notation is that of MOBTERM_LK6/LK7/LK9/LK11: $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)`, $S$ is the 187 rule-4 No edges in [mobterm_lk6_S_L11.txt](mobterm_lk6_S_L11.txt), and $H=G[X]\cup S$. [Script](mobterm_lk14.py) · [Log](mobterm_lk14.log) · [Certificates](mobterm_lk14_cert.txt)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (b).** Both transversal bounds are certified without trusting a solver:
$$20\le \min\{|T| : H-T \text{ bipartite}\}\le 22,\qquad 20\le \min|T'|\le 22,$$
where $T'$ is as in LK9 (every block of $H-T'$ that contains an $S$ edge is bipartite). So the OCT lemma of LK11 §2 ($\nu\le|T|$) cannot give anything below $\nu_{\rm nhp}(H)\le20$, and LK9's type split ($\nu\le1+|T'|$) cannot give anything below $\nu\le21$. The barrier is 20, not 17. LK11's "about 17" was the MILP's reported dual bound at the time limit, and that bound was weak. The bounds on $\nu$ and $\tau$ themselves are unchanged: $2\le\nu_{\rm nhp}(H)\le22$ and $6\le\tau_{\rm nhp}(H)\le22$.

## 1. Fractional odd cycle packings bound transversals [paper proof]

**Lemma.** Let $\mathcal C$ be a family of odd cycles of $H$ with weights $y_C\ge0$ such that $\sum_{C\ni v}y_C\le1$ for every vertex $v$.
1. Every odd cycle transversal $T$ satisfies $|T|\ge\sum_C y_C$.
2. If every $C\in\mathcal C$ uses an $S$ edge, then every LK9 set $T'$ satisfies $|T'|\ge\sum_C y_C$.

*Proof.* (1) $T$ meets every odd cycle, so $\sum_C y_C\le\sum_C y_C|C\cap T|=\sum_{v\in T}\sum_{C\ni v}y_C\le|T|$. (2) The same computation works once we know that $T'$ meets every odd cycle $C$ that uses an $S$ edge. If $C$ avoided $T'$, then $C$ would be a cycle of $H-T'$. A cycle lies inside a single block, so that block contains the $S$ edge of $C$ and the odd cycle $C$. That contradicts the choice of $T'$. ∎

## 2. The certificates [exact computation]

[mobterm_lk14_cert.txt](mobterm_lk14_cert.txt) (its sha256 is pinned in the script) lists two packings. Each line is `tag a v1 … vk`: a cycle $v_1\cdots v_kv_1$ with integer weight $a$, read as $y_C=a/10^6$.

| family | cycles | lengths | max vertex load | total $\sum y_C$ | bound |
|---|---|---|---|---|---|
| `O`: odd cycles of $H$ | 144 | 3..273 | $\le1$ | 19.743700 | $\min|T|\ge20$ |
| `T`: odd cycles of $H$ through an $S$ edge | 148 | 3..295 | $\le1$ | 19.281419 | $\min|T'|\ge20$ |

The script rebuilds $H$ with `mobterm_lk7.build()`. For every listed cycle it checks that the vertices are distinct, that consecutive vertices (including $v_k v_1$) are adjacent in $H$, and that the length is odd. For family `T` it also checks that at least one of the cycle's edges is in $S$. It then sums the vertex loads in exact integers and asserts that each is at most $10^6$ and that each total is above $19\cdot10^6$. It also re-checks that LK11's 22-set $T_H$ leaves $H-T_H$ bipartite. $T_H$ is a valid $T'$ too, which gives both upper bounds of 22.

**How the packings were found** (the search code is not part of the check; only the listed certificates are certified). They come from column generation on the packing LP $\max\sum y_C$ subject to vertex loads $\le1$, solved with HiGHS (scipy). For `O`, the pricing step finds a minimum-weight odd closed walk through each vertex of $T_H$ (every odd cycle meets $T_H$), using Dijkstra on the parity double cover with the LP duals as vertex weights, and then extracts an odd simple cycle from that walk. The pricing ended with no improving cycle, so 19.7437 is the LP optimum up to floating point. That makes the fractional OCT about 19.74, and an integral packing argument could not do better than 20. For `T`, the pricing step looks, for each $S$ edge $ab$, for a cheapest even $a$–$b$ path in $H-ab$. Non-simple walks are skipped, so 19.28 is a valid packing value but is **not claimed** to be the LP optimum. The weights were rounded down to multiples of $10^{-6}$ before writing the certificate, which keeps every load $\le1$. A side result from the search, which is not certified here: a time-limited MILP over the 1110 generated `O` columns found 15 pairwise vertex-disjoint odd cycles in $H$.

## 3. What remains [open]

- **Exact min OCT and min $T'$.** Each lies in $\{20,21,22\}$. Closing the gap would need an integral argument, because the LP for OCT is at about 19.74. This would not change the picture: transversal routes give $\nu\le20$ at best. **[open]**
- **ν small (outcome (a)).** This is still open. Since $H$ has fractional odd cycle packings of value about 19.7, a proof of $\nu_{\rm nhp}(H)\le16$ cannot rest only on the fact that every witness contains an odd cycle (through an $S$ edge). It has to use more of the structure of non-h-perfect induced subgraphs, for example of type-2 witnesses. **[open]**

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk4`, `mobterm_tau6`, `mobterm_lk7`) are unchanged.

## Reproduce

```sh
python3 -IB mobterm_lk14.py | cmp - mobterm_lk14.log
```
The run takes about 41 s (41 s measured, mostly `mobterm_lk7.build()`) at 94 MB peak RSS (`/usr/bin/time -v`). The time goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
