# MOBTERM_LK13 — the fractional deletion number of the L=11 host: 292/81 ≤ τ*_nhp(H) ≤ 22 (Erdős #530, BOUND P9ax, t-d0bd9c33f9)

Erdős #530, BOUND P9ax. This note addresses [MOBTERM_LK7 §3](MOBTERM_LK7.md) [open], the fractional version. Notation is that of MOBTERM_LK7. $H=G[X]\cup S$ with $X=$ `ep2.embed_mobius(11,11,9,5,5,30,5)` and $S$ the 187 rule-4 No edges of [mobterm_lk6_S_L11.txt](mobterm_lk6_S_L11.txt). [Script](mobterm_lk13.py) · [Log](mobterm_lk13.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

$$\tau^*_{\rm nhp}(H)=\min\Big\{\textstyle\sum_v z_v : z\ge0,\ z(W)\ge1 \text{ for every } W \text{ with } H[W] \text{ not h-perfect}\Big\},$$
which by LP duality equals the maximum $\sum_W y_W$ over fractional packings $y\ge0$ of such $W$ with every vertex load $\sum_{W\ni v}y_W\le1$.

**Outcome (a):** $\dfrac{292}{81}\approx3.6049\le\tau^*_{\rm nhp}(H)\le22$.

## 1. Lower bound 292/81 [exact computation + paper proof]

The script rebuilds MOBTERM_LK9 §2's certified family of 129 members with the imported functions. It calls `mobterm_lk7.build`, `clean_witness`, `ball`, `shrink` and `certify_exact`, and `mobterm_lk9.lemma_f_witnesses` and `fam_ok`, with the same calls as LK9's `main`.

- **124 clean Lemma F witnesses.** These are MOBTERM_TAU6 Lemma F witnesses routed in $G[X]$ with no $S$ edge inside, so $H[W]=G[X][W]$ (asserted again here). Each is exactly a $K_4$ subdivision (`ep3.k4_structure`), and `ep3.certify` gives $w\cdot x>\alpha_w$.
- **5 S-atoms.** These have sizes 10, 14, 14, 16 and 17. Each has a rational point checked by `census.check_point` with $\sum x>\alpha$ ($w=1$).

So every member is an induced subgraph of $H$ that is not h-perfect. The fractional packing LP over this family is solved by HiGHS. The solution is converted to `Fraction`s (limit_denominator $10^6$, with a scale-down step if any load exceeded 1; the exact sums equal the HiGHS values). The script then asserts exactly that every vertex load is $\le1$. Weak duality gives $\tau^*_{\rm nhp}(H)\ge\sum y$.

| family | members | exact packing $\sum y$ | exact dual $\sum z$ |
|---|---|---|---|
| clean Lemma F witnesses | 124 | 211/81 ≈ 2.6049 | 211/81 |
| S-atoms | 5 | 1 | 1 |
| whole family | 129 | **292/81 ≈ 3.6049** | 292/81 |

The packing uses 15 members, with weights in $\{8/81, 4/27, 16/81, 2/9, 1/3, 65/81\}$. An exact dual $z$ on 26 vertices satisfies $z(W)\ge1$ for all 129 members (asserted), with $\sum z=292/81$. So $292/81$ is exactly the LP optimum over this family. A larger family is needed to go higher. Both vectors are printed in the log.

The S-atoms add exactly 1: they pairwise intersect (LK9), so together they pack at most 1. The optimum uses them alongside the clean witnesses without loss.

**Comparison [exact computation].** On $G[X]$, FRACCOVER5 item 1 gives $\tau^*_{\rm nhp}(G[X])\ge c_{11}=\frac{38881}{10648}\approx3.6515$ (the closed form $\frac k2-\frac{k^2}{2(k+1)}(\frac{k-2}{k})^5$, equal to the sum of FRACCOVER4's masses). The certified $H$-bound $292/81$ is $\approx0.047$ below this. The bound on $G[X]$ does not transfer to $H$ as it stands: $G[X]$ is a spanning subgraph of $H$, not an induced one, so $\tau^*_{\rm nhp}$ need not be monotone between them. FRACCOVER's members that contain both ends of an $S$ edge lose their certificate. **[paper proof]** For the Lemma F family, 205 of the 330 specs are lost this way (log §3). **[exact computation]**

## 2. Upper bound 22 [paper proof + exact computation]

Let $z$ be the indicator vector of `mobterm_lk11.T_H` (22 vertices, imported). The script checks again by BFS that $H-T_H$ is bipartite. Bipartite graphs are perfect, hence h-perfect. So every non-h-perfect $H[W]$ contains an odd cycle, which meets $T_H$, and $z(W)\ge1$. Thus $\tau^*_{\rm nhp}(H)\le\tau_{\rm nhp}(H)\le22$ (MOBTERM_LK11). The script also asserts that every one of the 129 members meets $T_H$.

## 3. What remains [open]

- **The gap $[292/81,\,22]$.** A larger certified family would raise the lower bound. Examples are TAU5-style odd-$K_4$ witnesses in $H$ with no $S$ chord, translates of the FRACCOVER2 column families that avoid $S$, and atoms from balls larger than 40 vertices. A non-integral cover would lower the upper bound, but certifying one requires a proof that every witness is hit, as in FRACCOVER3's cycle cover, now with the $S$ chords. **[open]**
- **Option (b), the exact FRACCOVER mass lost on $H$.** FRACCOVER5 item 1's packing lives on general induced odd subdivisions. Re-instantiating it on the `embed_mobius` routing of $X$ and counting the members killed by $S$ is not done here. **[open]**
- **For $c^*$.** Any bound $c^*\ge\tau^*/\nu^*$ from $\Gamma_{11}$ also needs an upper bound on the fractional packing side, and none beyond 22 is known. **[open]**

No Lean changes. Imported modules (`ep2`, `ep3`, `census`, `mobterm_lk4`, `mobterm_tau6`, `mobterm_lk7`, `mobterm_lk9`, `mobterm_lk11`) are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed:

```sh
python3 -IB mobterm_lk13.py | cmp - mobterm_lk13.log
```

The run takes about 2 min (112–120 s measured, three runs) at about 100 MB peak RSS (`/usr/bin/time -v`). It is deterministic: two runs gave byte-identical logs. The time goes to stderr. The script refuses to run under `-O` and ends with `ALL CHECKS PASSED`.
