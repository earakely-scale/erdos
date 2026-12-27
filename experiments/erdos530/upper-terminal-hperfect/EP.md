# EP — packing vs cover for odd-K₄ atoms in two-pair induced graphs (Erdős #530, BOUND P8, t-96564474e9)

**Question (P8).** Take a graph induced on integer sites by two recorded pairs, i.e. sums $S=\{s_1,s_2\}$ and lengths $D=\{d_1,d_2\}$, as in realize.py mode (b). Is $\tau\le f(\nu,\Delta)$ with $f$ linear in $\nu$? Here $\nu$ is the maximum number of vertex-disjoint induced odd-$K_4$ subdivisions and $\tau$ is the minimum number of vertices meeting all of them.

**Outcome: (b), for a stated class.** There is a paper proof of the linear bound $\tau\le 2B\,\nu$, where $B=\max(D\cup\{|s_2-s_1|\})$. It holds for every set of sites and for atoms of every size, with no cap; in fact it holds for every family of connected induced subgraphs. The constant depends on the host parameter $B$, not on $\Delta$ (every two-pair graph has $\Delta\le6$). Whether a bound in terms of $\nu$ and $\Delta$ alone exists stays **[open]**; see §4. The exact computations (§3) agree with the theorem, and on every host tested they give $\tau\le 3\nu$.

Labels: **[paper proof]**, **[exact computation]** (exact MILP / integer checks, under the stated cap $s$ on atom size), **[conjectured]**, **[open]**.

## 1. Definitions

An *atom* is a vertex set $U$ such that $G[U]$ is a subdivision of $K_4$ (four branch vertices of degree 3, six internally disjoint branch paths) whose four triangle faces are odd cycles. The task fixes this definition. $[\mathrm{tf}]$ marks the triangle-free atoms, the class COVER/INDUCED care about. $K_4$ itself and some atoms with a triangle are h-perfect. Atoms with a parity pattern like `G?LTMO` (COVER §4) are h-perfect too, so ν/τ for "all atoms" is an upper envelope for the non-h-perfect ones.

## 2. The fold bound [paper proof]

**Theorem.** Let $X\subset\mathbb Z$ be any finite set of sites, $S$ a finite set of sums, $D$ a finite set of lengths, and $G$ the graph on $X$ with $uv\in E$ iff $p_u+p_v\in S$ or $|p_u-p_v|\in D$. Fix $s_1\in S$, put $B=\max(D\cup\{|s-s_1|:s\in S\})$ and assume $B\ge1$. Then every family $\mathcal F$ of vertex sets $U$ with $G[U]$ connected satisfies
$$\tau(\mathcal F)\le w\,\nu(\mathcal F)\le 2B\,\nu(\mathcal F),\qquad w=\max_r\bigl|\{x\in X: r-B<f(x)\le r\}\bigr|,$$
where $f(x)=|p_x-s_1/2|$. For two recorded pairs, $B=\max(d_1,d_2,|s_2-s_1|)$. The assumption $B\ge1$ is needed: with $S=\{s_1\}$ and $D=\emptyset$ this $B$ is $0$ and the window $(r-B,r]$ is empty, but a single $s_1$-edge already needs a cover of size 1. (Any larger integer may be used for $B$, so $B=1$ works there.)

**Lean status.** `ErdosSwarm/Erdos530FoldBound.lean` Lean-checks this theorem, with both the window count $w$ and $2B$, and §5's deletion bound with both constants; the $(\nu,\Delta)$ question of §4 stays open.

*Proof.* (1) **Every edge moves $f$ by at most $B$.** For a length edge, $|f(u)-f(v)|\le|p_u-p_v|\in D$ by the triangle inequality. For a sum edge $p_u+p_v=s$, write $y=p_v-s_1/2$. Then $p_u-s_1/2=(s-s_1)-y$, so $|f(u)-f(v)|=\bigl||s-s_1-y|-|y|\bigr|\le|s-s_1|$. In particular an $s_1$-edge keeps $f$ fixed.
(2) **Windows are small.** The values of $f$ lie in one coset of $\mathbb Z$ in $\tfrac12\mathbb Z$, so a half-open window $(r-B,r]$ contains at most $B$ of them. Each value is taken by at most two sites, $s_1/2\pm f$. So the window holds at most $2B$ sites.
(3) **Greedy.** Let $A_1\in\mathcal F$ minimise $r_1=\max_{x\in A_1}f(x)$ and let $W_1=f^{-1}(r_1-B,r_1]$. Take any $A\in\mathcal F$ with $\min_A f\le r_1$. By the choice of $A_1$, $\max_A f\ge r_1$. Walk inside the connected graph $G[A]$ from a vertex with $f\le r_1$ to one with $f\ge r_1$. If the walk never exceeds $r_1$, its endpoint has $f=r_1\in W_1$. Otherwise the last vertex before it first exceeds $r_1$ has $f\le r_1$, and $f>r_1-B$ by (1). Either way $A$ meets $W_1$. Every atom that misses $W_1$ therefore has $\min f>r_1\ge\max_{A_1}f$, so it is disjoint from $A_1$. Repeat on the atoms missing $W_1$. This gives disjoint $A_1,\dots,A_k$ (so $k\le\nu$) and a cover $W_1\cup\dots\cup W_k$ of size at most $kw\le 2Bk$. ∎

Remarks. (i) The theorem needs no cap on $|U|$, and it covers odd holes, odd wheels and every other connected obstruction too. (ii) Far from the centre $s_1/2$ (both endpoints with $f>\max D/2$, so that no length edge joins the two sides of $s_1/2$), the two-pair host is the Cayley graph $\mathrm{Cay}(\mathbb Z\times\mathbb Z_2,\{(\pm d_1,0),(\pm d_2,0),(0,1),(\pm(s_2-s_1),1)\})$. Write a site as $s_1/2\pm f$; reading $f$ along $\mathbb Z$ with the sign in $\mathbb Z_2$ turns the theorem into the statement that this graph has bandwidth $O(B)$. (iii) Integer checks: `ep.fold_cover` recomputes $f$ and asserts (1) on every edge of every host, then runs the greedy. It asserts that the cover hits every enumerated atom, that the greedy atoms are pairwise disjoint, and that $|\text{cover}|\le k\,w\le 2Bk$.

## 3. Exact computations [exact computation]

`ep.py` imports `induced.py` (`family_b`, `induced_edges`) and `cover.py` (`family`, `is_tf_odd_k4`); nothing is copied. For each host it does the following.
- **Enumeration.** It lists every connected $U$ with $|U|\le s$ by ESU (Wernicke 2006), pruned by two properties that are monotone along induced supersets: maximum induced degree ≤3, and at most four vertices of induced degree 3. Candidates have every degree in $\{2,3\}$ and exactly four 3s.
- **Independent check.** `check_atom` decides each candidate without the enumerator's adjacency. It recomputes $G[U]$ from the sites, $S$ and $D$, walks the six branch paths, checks that they are internally disjoint and cover $U$, and tests the four faces for odd length. Triangle-free atoms are also cross-checked with `cover.is_tf_odd_k4`.
- **ν and τ.** Both come from exact MILP (scipy HiGHS), with integrality of the solutions asserted, plus the LP value $\tau_f=\nu_f$. The optimal packing and hitting set are logged as site sets and re-verified with integer arithmetic (pairwise disjoint; every atom hit).

| host | class | n | Δ | cap s | atoms ≤ s | ν | τ | τ_f | B | w | fold cover |
|---|---|---|---|---|---|---|---|---|---|---|---|
| B_1 S=[14, 17] D=[5, 1] | all | 8 | 3 | 8 | 1 | 1 | 1 | 1.0000 | 5 | 7 | 6 |
| B_1 S=[14, 17] D=[5, 1] | tf | 8 | 3 | 8 | 1 | 1 | 1 | 1.0000 | 5 | 7 | 6 |
| B_2 S=[23, 26] D=[8, 1] | all | 10 | 3 | 10 | 1 | 1 | 1 | 1.0000 | 8 | 9 | 8 |
| B_2 S=[23, 26] D=[8, 1] | tf | 10 | 3 | 10 | 1 | 1 | 1 | 1.0000 | 8 | 9 | 8 |
| B_3 S=[32, 35] D=[11, 1] | all | 12 | 3 | 12 | 1 | 1 | 1 | 1.0000 | 11 | 11 | 10 |
| B_3 S=[32, 35] D=[11, 1] | tf | 12 | 3 | 12 | 1 | 1 | 1 | 1.0000 | 11 | 11 | 10 |
| B_4 S=[41, 44] D=[14, 1] | all | 14 | 3 | 14 | 1 | 1 | 1 | 1.0000 | 14 | 13 | 12 |
| B_4 S=[41, 44] D=[14, 1] | tf | 14 | 3 | 14 | 1 | 1 | 1 | 1.0000 | 14 | 13 | 12 |
| B_5 S=[50, 53] D=[17, 1] | all | 16 | 3 | 16 | 1 | 1 | 1 | 1.0000 | 17 | 15 | 14 |
| B_5 S=[50, 53] D=[17, 1] | tf | 16 | 3 | 16 | 1 | 1 | 1 | 1.0000 | 17 | 15 | 14 |
| B_6 S=[59, 62] D=[20, 1] | all | 18 | 3 | 18 | 1 | 1 | 1 | 1.0000 | 20 | 17 | 16 |
| B_6 S=[59, 62] D=[20, 1] | tf | 18 | 3 | 18 | 1 | 1 | 1 | 1.0000 | 20 | 17 | 16 |
| [1,19] S=[14, 17] D=[5, 1] | all | 19 | 6 | 10 | 51 | 1 | 2 | 1.8727 | 5 | 10 | 10 |
| [1,19] S=[14, 17] D=[5, 1] | tf | 19 | 6 | 10 | 41 | 1 | 2 | 1.6667 | 5 | 10 | 10 |
| [1,19] S=[14, 17] D=[5, 1] | all | 19 | 6 | 14 | 60 | 1 | 3 | 1.8788 | 5 | 10 | 10 |
| [1,19] S=[14, 17] D=[5, 1] | tf | 19 | 6 | 14 | 49 | 1 | 2 | 1.6667 | 5 | 10 | 10 |
| [1,19] S=[14, 17] D=[5, 1] | all | 19 | 6 | 18 | 60 | 1 | 3 | 1.8788 | 5 | 10 | 10 |
| [1,19] S=[14, 17] D=[5, 1] | tf | 19 | 6 | 18 | 49 | 1 | 2 | 1.6667 | 5 | 10 | 10 |
| [1,28] S=[23, 26] D=[8, 1] | all | 28 | 6 | 10 | 320 | 2 | 4 | 2.4545 | 8 | 16 | 24 |
| [1,28] S=[23, 26] D=[8, 1] | tf | 28 | 6 | 10 | 219 | 1 | 3 | 2.2857 | 8 | 16 | 16 |
| [1,28] S=[23, 26] D=[8, 1] | all | 28 | 6 | 12 | 1356 | 2 | 4 | 2.6231 | 8 | 16 | 24 |
| [1,28] S=[23, 26] D=[8, 1] | tf | 28 | 6 | 12 | 1023 | 2 | 4 | 2.5383 | 8 | 16 | 16 |
| [1,28] S=[23, 26] D=[8, 1] | all | 28 | 6 | 14 | 1899 | 2 | 4 | 2.6232 | 8 | 16 | 24 |
| [1,28] S=[23, 26] D=[8, 1] | tf | 28 | 6 | 14 | 1521 | 2 | 4 | 2.5390 | 8 | 16 | 16 |
| [1,37] S=[32, 35] D=[11, 1] | all | 37 | 6 | 8 | 8 | 2 | 2 | 2.0000 | 11 | 22 | 15 |
| [1,37] S=[32, 35] D=[11, 1] | tf | 37 | 6 | 8 | 2 | 1 | 1 | 1.0000 | 11 | 22 | 22 |
| [1,37] S=[32, 35] D=[11, 1] | all | 37 | 6 | 10 | 171 | 2 | 4 | 2.8305 | 11 | 22 | 15 |
| [1,37] S=[32, 35] D=[11, 1] | tf | 37 | 6 | 10 | 112 | 2 | 3 | 2.5500 | 11 | 22 | 19 |
| [1,46] S=[41, 44] D=[14, 1] | all | 46 | 6 | 8 | 8 | 2 | 2 | 2.0000 | 14 | 28 | 18 |
| [1,46] S=[41, 44] D=[14, 1] | tf | 46 | 6 | 8 | 2 | 1 | 1 | 1.0000 | 14 | 28 | 28 |
| B_1 shifts [0, 2, 4, 6, 8] S=[14, 17] D=[5, 1] | all | 14 | 6 | 8 | 6 | 1 | 2 | 1.3333 | 5 | 10 | 9 |
| B_1 shifts [0, 2, 4, 6, 8] S=[14, 17] D=[5, 1] | tf | 14 | 6 | 8 | 3 | 1 | 1 | 1.0000 | 5 | 10 | 9 |
| B_2 shifts [0, 3, 6, 9] S=[23, 26] D=[8, 1] | all | 19 | 6 | 10 | 17 | 1 | 1 | 1.0000 | 8 | 15 | 12 |
| B_2 shifts [0, 3, 6, 9] S=[23, 26] D=[8, 1] | tf | 19 | 6 | 10 | 4 | 1 | 1 | 1.0000 | 8 | 15 | 15 |
| B_2 shifts [0, 1, 2, 3] S=[23, 26] D=[8, 1] | all | 20 | 6 | 10 | 28 | 1 | 2 | 1.3333 | 8 | 16 | 12 |
| B_2 shifts [0, 1, 2, 3] S=[23, 26] D=[8, 1] | tf | 20 | 6 | 10 | 5 | 1 | 1 | 1.0000 | 8 | 16 | 16 |
| B_3 shifts [0, 4, 8] S=[32, 35] D=[11, 1] | all | 24 | 6 | 12 | 60 | 1 | 2 | 1.6667 | 11 | 19 | 15 |
| B_3 shifts [0, 4, 8] S=[32, 35] D=[11, 1] | tf | 24 | 6 | 12 | 37 | 1 | 2 | 1.4000 | 11 | 19 | 19 |
| climb m=1 | all | 26 | 6 | 8 | 14 | 2 | 3 | 2.3333 | 5 | 9 | 18 |
| climb m=1 | tf | 26 | 6 | 8 | 10 | 2 | 2 | 2.0000 | 5 | 9 | 18 |
| climb m=1 | all | 36 | 6 | 8 | 50 | 3 | 4 | 3.7500 | 5 | 10 | 27 |
| climb m=1 | tf | 36 | 6 | 8 | 43 | 3 | 4 | 3.5556 | 5 | 10 | 27 |
| climb m=2 | all | 29 | 6 | 10 | 263 | 2 | 4 | 2.5000 | 8 | 16 | 15 |
| climb m=2 | tf | 29 | 6 | 10 | 184 | 1 | 3 | 2.1613 | 8 | 16 | 15 |

Part 3 shifts the sites below $s_1/2$ by $+k$ and those above by $-k$, which keeps every sum edge. Part 4 is a seeded hill-climb over site sets in a window, rewarding $(\tau-\nu,\#\text{tf atoms})$; the best site sets are in the log. Every row's packing and hitting set are in `ep.log`. Over all 44 rows, $\max\tau/\nu=3$, attained with $\nu=1$, $\tau=3$ (intervals $[1,19]$ for $B_1$ in the all class at $s\ge14$, and $[1,28]$ for $B_2$ in the tf class at $s=10$, plus climb $m=2$ tf). The fold cover is always far from optimal: it guarantees linearity, not the constant.

## 4. What remains [open] / [conjectured]

- **A bound in $\nu$ and $\Delta$ alone [open].** The theorem's constant is $2B$, and $B$ can be as large as the site span. An Escher-wall-type obstruction would need $\nu$ bounded and $\tau\to\infty$ while $B\to\infty$. Locally, the bulk Cayley graph of §2(ii) looks like a 2-dimensional lattice (the $\pm d_1,\pm d_2$ moves) doubled by the rungs, so large walls are not excluded a priori. None of the hosts computed here comes close: the largest ratio found is $\tau/\nu=3$, at $\nu=1$.
- **[conjectured]** At bounded atom size $s$, two-pair hosts satisfy $\tau\le 3\nu$. This is supported only by the rows above, under their caps.
- [SIGFOLD.md](SIGFOLD.md) (P8b) folds each (T5) signature class in its own orbit, which gives $\tau_{\rm nhp}\le\sum_\sigma4\lceil B_\sigma/g_\sigma\rceil\nu_\sigma$; this equals $5\nu$ on DENSITY's replays and gains nothing on EP2's hosts.

## 5. What this means for P3

P3 needs a deletion set of $\varepsilon m$ vertices that makes the terminal graph h-perfect. A disjoint union of h-perfect graphs is h-perfect (its stable set polytope is the product), so every minimal non-h-perfect induced subgraph is connected. Applying the theorem to $\mathcal F=\{U: G[U]\text{ minimal non-h-perfect}\}$ therefore gives, in any host with sums $S$ and lengths $D$, a set of at most $w\,\nu_{\rm nhp}\le 2B\,\nu_{\rm nhp}$ vertices whose deletion leaves an h-perfect graph. Here $\nu_{\rm nhp}$ is the maximum number of disjoint minimal non-h-perfect induced subgraphs, the quantity P1 bounds. The bound holds whatever their sizes, so it covers the arbitrarily long $F(3,2m+1)$ of INDUCED.md. (Hosts with more than two sums or lengths are covered too, with $B$ as defined in §2.) So P3's hypothesis holds in this class whenever $\nu\cdot w=o(m)$, e.g. when $\nu=o(m/B)$. The P1 barrier side supplies $o(m)$ disjoint atoms. This closes the gap only if $B$ (more precisely the window count $w$) is bounded, or grows slower than $m/\nu$. For hosts whose recorded pairs have $B\asymp$ site span, the factor $w$ can be $\Theta(m)$ and the bound is vacuous. The remaining step for P3 in the two-pair class is therefore the $(\nu,\Delta)$ question of §4, or a bound on $\nu\cdot w$ for terminal graphs.

## Reproduce

```
python3 experiments/erdos530/upper-terminal-hperfect/ep.py > ep.log
```
One run took 4 min 07 s wall with peak RSS 91 MB (`/usr/bin/time -v`); a second run reproduced `ep.log` byte for byte (`cmp`). Stdlib + numpy/scipy (HiGHS). The script refuses to run without assertions, the log is deterministic, and timings go to stderr only.
