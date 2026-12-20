# DENSITY4_NWR: N(δ) and Σwr over every realizable wheel δ as k grows (Erdős #530, BOUND part P6v)

This note answers item 1 of "What remains" in [DENSITY4_WR](DENSITY4_WR.md) by measurement. It asks whether two quantities stay bounded as $k$ grows: $N(\delta)$ from Lemma B2, and the worst-case $\sum_{j'}\mathrm{wr}_{j'}(\delta)$ left over by Lemma A4. It proves no $k$-free bound and claims no value of $P$. Notation is DENSITY4_WR's.

## Setup [exact computation]

[density4_nwr.py](density4_nwr.py) imports `density4_wr` unchanged and uses `layout_greedy(6, "ordinary", k, 3, 9216)`. That is WR's greedy layout: $L=6$, $T=36$, $h=3$, $w=33$, $P=9216$, $n_R=80$, with greedy rulers, seeded positions and `draw_region` regions. It runs for $k=2,4,8,16,32$; all of them fit. For every pool $j$ and every realizable $\delta=\sigma_j\Delta+e$ (WR §3's set: $0\le\Delta<P$, $e\in\{0\}\cup\pm\mathrm{diff}(D_j)$, $\delta\ge1$; 285,680 values per pool), it computes:

- $N(\delta)$: the number of pools $j'\ne j$ with a region pair at difference $\delta$ that is **not** s-family. Here s-family means both sites are in the same record and on the same side, as in Lemma B2.
- **worst-case Σwr**: $\sum_{j'\ne j}$ (the sum of the $w$ largest $c_{j'}(\delta,p)$ over $p\in\{0,\dots,P-1\}$), with Lemma A1's $c$. This is the largest $\sum_{j'}\mathrm{wr}_{j'}(\delta)$ that any choice of position sets can give.
- **drawn Σwr**: $\sum_{j'\ne j}\sum_{p\in\mathrm{pos}_{j'}}c_{j'}(\delta,p)$.
- the number of pools $j'$ with $C_{j'}(\delta)>0$ at the same $\delta$.

It computes $c_{j'}(\delta,\cdot)$ from the residue of $\delta-\omega_{j'}$ mod $\sigma_{j'}$. It looks only at the pools whose window $[\omega_{j'}-\rho_{j'},\ \omega_{j'}+\overline W_{j'}]$ contains $\delta$, since $c=0$ outside it.

**Cross-checks (assertions, 0 failures):**

1. For every pool and every difference, the labelled non-s-family pair count equals the direct region-pair count `diff_counter(region)` minus Lemma B1's s-family part (20 if $\delta\le\mathrm{bw}$, $s\mid\delta$ and $\delta/s\in(B-B)_{>0}$, else 0).
2. At every realizable $\delta$ in a pool's window, drawn wr equals the direct region–wheel pair count `diff_counter(region, wheel)`. Wherever the residue method finds $C=0$, the direct count is also 0.
3. Lemma A4 ($C_{j'}(\delta)>0\Rightarrow S_{j'}<S_j$).
4. For $k\le4$: $c_{j'}(\delta,\cdot)$ recounted by brute force over $\mathrm{Reg}\times D$ at every realizable $\delta$ with $C>0$ and at 2000 seeded realizable $\delta$ per $(j,j')$, with drawn wr also checked against that brute-force count. That is 129,524 checks at $k=2$ and 527,408 at $k=4$.

## Results ([density4_nwr.log](density4_nwr.log)) [exact computation]

| k | max N(δ) (pool, δ) | max worst-case Σwr (pool, δ) | max drawn Σwr | most pools with C>0 at one δ (pool, δ) |
|---|---|---|---|---|
| 2 | 1 (0, 34) | 17 (1, 601264) | 3 | 1 (1, 377892) |
| 4 | 2 (0, 1683) | 20 (1, 604577) | 3 | 2 (3, 2184165) |
| 8 | 2 (0, 1683) | 18 (1, 674822) | 3 | 5 (7, 5137367) |
| 16 | 3 (8, 63013) | 18 (1, 616355) | 3 | 7 (11, 9221733) |
| 32 | 2 (0, 1683) | 19 (1, 651522) | 3 | 11 (29, 18014577) |

Per-pool maxima are in the log. The greedy rulers are the same for every $k$ (prefixes of one sequence). The regions and positions are drawn from a stream seeded with $k$, so the pool-0 rows differ between $k$ values even where the numbers agree.

Observations [exact computation, these five layouts only]:

- $\max N(\delta)$ stays between 1 and 3 up to $k=32$. B2's known bound is $k-1=31$.
- In every pool at every $k$, the maximum worst-case Σwr comes from a **single** pool $j'$. The log's "at the worst-case delta" count is 1 for all 57 pools that have a shorter pool. It is 0 for the 5 pools with the shortest ruler, which receive no wr (A4). The maximum (17–20) does not grow from $k=2$ to $k=32$. Neither does the drawn Σwr (at most 3).
- The number of pools with $C_{j'}(\delta)>0$ at a single $\delta$ **does** grow: 1, 2, 5, 7, 11. Where many pools meet, each contributes little, so the worst-case sum there stays below the single-pool maximum.

## Paper part

**[proved on paper] Lower bound by the overlap count.** For every $\delta$,
$$\text{worst-case }\Sigma\mathrm{wr}(\delta)\ \ge\ \#\{j': C_{j'}(\delta)>0\}.$$
*Proof.* A pool with $C_{j'}(\delta)>0$ has some $p$ with $c_{j'}(\delta,p)\ge1$. Since $w\ge1$, the sum of its $w$ largest $c$ values is at least 1. $\square$

With the table, this gives worst-case Σwr $\ge11$ at $k=32$ (pool 29, $\delta=18014577$) [exact computation].

**[proved on paper] Per-pool term is $k$-free.** For each $j'$, the sum of the $w$ largest $c_{j'}(\delta,p)$ is at most $\min(6w,\,C_{j'}(\delta))\le\min(6w,6n_R)$ by Lemma A1. So the worst case is at most $6\min(w,n_R)\cdot\#\{j':S_{j'}<S_j,\ C_{j'}(\delta)>0\}$. All of the $k$-dependence sits in the overlap count, and the same holds for $N(\delta)$ with per-pool weight $2(h+1)$.

**[heuristic] The overlap count grows with $k$ in this layout.** The windows $[\omega_{j'}-\rho_{j'},\omega_{j'}+\overline W_{j'}]$ of the shorter pools overlap; for example, $\rho$ and $\omega$ grow roughly linearly in $S$. Inside its window, pool $j'$ has $C_{j'}(\delta)>0$ exactly when $\delta-\omega_{j'}$ lies in one of at most $6n_R$ residues mod $\sigma_{j'}$ and the matching $p$ is in range. Nothing in the layout links these residue conditions across pools. So for a pool with many shorter pools, some realizable $\delta$ meets many of them, and the measured counts 1, 2, 5, 7, 11 fit this. If it continues, the lower bound above eventually exceeds the single-pool maximum (about 20). Then the worst-case Σwr would grow with $k$, although every measured $k\le32$ stays at 17–20. No $\delta$ found at $k\le32$ shows this crossing.

**[open]** A $k$-free worst-case bound for either $N(\delta)$ or Σwr under this layout. So is any layout change that provably caps the overlap count; one candidate is window placements making the wr windows of different pools disjoint on the realizable $\delta$ of every longer pool, at the price of a larger $M$. Nothing is claimed beyond $k=32$.

## Runtime

`python3 -IB density4_nwr.py > density4_nwr.log`: 5 min 40 s wall (340 s for the five $k$ values: 15 / 62 / 33 / 55 / 174 s) on a shared host (load ≈ 16 on 4 cores). Peak RSS 243 MB (`/usr/bin/time -v`). An earlier run without the overlap column took 4 min 32 s. Seeds are fixed strings, so the log is deterministic. Log sha256 `401f04e3…`.
