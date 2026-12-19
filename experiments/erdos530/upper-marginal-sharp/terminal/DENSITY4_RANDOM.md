# DENSITY4: non-dilation pools (Erdős #530, BOUND part P6a)

[DENSITY2_TIES](DENSITY2_TIES.md) separates its $k$ pools by scaling pool $j$ by the $j$-th prime $s_j$ above the pool width $W_0$. That is where the $(\log m)^{-1/3}$ in $t=\Theta(m^{19/24}(\log m)^{-1/3})$ comes from. [DENSITY3](DENSITY3.md)'s second [open] bullet suggests random block placement instead. This note tests that suggestion at exact replay sizes. It does **not** settle P6 or either DENSITY3 [open] case.

- **[exact computation]** At 10 ordinary-table rows ($L=6,8,10$; $k$ up to 8), a seeded random layout with unscaled pools passes every DENSITY2_TIES assertion. The final graph is the same under lex, revlex and five seeded orders.
- **[exact computation]** Its $t/(MV)^{1/3}$ lies between $0.018$ and $0.079$. At $k\ge2$, DENSITY2_TIES's value at the same $L,k$ is $0.0003$–$0.0005$. That gap is a finite-size effect (see Caveats), not evidence about the log.
- **[exact computation]** At $L=6$ the ratio is flat from $k=4$ to $k=8$ ($0.0253, 0.0259$); $k$ is the direction in which DENSITY2's log appears. In $L$ the data do not settle it: $0.0415, 0.0277, 0.0381$ at $k=2$ and $0.0253, 0.0250, 0.0179$ at $k=4$. At $L=10$, $k=4$ the bad-pair count was not monotone in $P$ (15, 19, 108 at $P=25600, 51200, 102400$), and the search only passed at $P=204800=T\cdot2^{11}$, the last grid value. **[heuristic]** So the drop there may be partly an unlucky draw on a coarse grid; this was not tested with other layout seeds. The dip at $L=8$, $k=2$ is the search rule's doing: an earlier version of the script capped the grid at $P=T\cdot2^9$, found no $h=3$ layout, and stopped at $h=4$, $P=16384$ with $0.0410$ (that layout also passed every assertion).
- **[heuristic]** The ratio should stay flat as $k\to\infty$: the layout's $M$ grows like $k^3$ and $t$ like $k$, with no $\log k$ factor. This is not proved. Two things are [open]: the asymptotics, and the final table.

## Layout ([exact computation]: what the script builds)

[density4_random.py](density4_random.py) keeps DENSITY2_TIES's helper layout inside each pool and changes three things. Every random choice comes from `Random("density4:L:table:k:hh:P:seed")` with layout seed 1.

1. **Labels.** Each pool gets its own 6-site ruler $D_j\ni0$, uniform among the 5-subsets of $[1,S]$ that are Sidon with doubles. Its 15 differences must be disjoint from those of earlier pools. $S$ starts at 31 and grows by 8 after every 20000 failed draws. A short difference therefore names its pool. This replaces the prime scaling.
2. **Wheel positions.** The $w=T-h$ wheels of a pool sit at a uniform random $w$-subset of $\{0,\dots,P-1\}$, with slot $2S_j+1$. There is no quadratic family.
3. **Record region.** This is DENSITY2_TIES's region with $D_j$, helper step $S_j+1$ and a uniform random 10-subset $A_j\subseteq[0,Z)$ that is Sidon with doubles, in place of the Golomb ruler. $Z$ starts at 56 and grows by 8. The 190 target differences of different pools are pairwise disjoint, so the target is Sidon (asserted).

The pools are **unscaled** and sit at $1+R\,a_j$, with Erdős–Turán indices $a_j=2qj+(j^2\bmod q)$ ($q$ the least prime $\ge k$) and $R=2\max_j\mathrm{width}_j+1$. By DENSITY3 Lemma 1, every additive four-set lies inside one pool, or has two sites in each of two pools with equal differences. The script builds the four-set index that way. At the row with $|U|\le1400$ ($L=6$, $k=1$) it asserts that this index equals `additive_quads` of the whole host.

**Search.** The script takes $h$ ascending over (3, 4, 5, 6, 8, …) and then $P=T\cdot2^i$ for $4\le i<12$. It keeps the first candidate whose exact initial loads are $=T$ on the marks and $<T$ on every other pair, and whose lex replay queries only the marks, ends with every wheel certified and keeps end vertex loads $<V$. Every rejected candidate is printed.

**Assertions on every order** (lex, revlex, seed:1–5), as in DENSITY2_TIES: the rule-4 queries are exactly the marks; the final live set is the target; the components are exactly the wheels and helper pairs; each edge's origin is its mark; every wheel has its certificate (`wheel_cert_ok`); end vertex loads are $<V$; edge-free four-sets are $\le 24mL^3$; and the final $(E,U,t)$ is the same as under lex.

## Results ([exact computation])

| $L$ | $k$ | $h$ | $P$ | $S$ | $t$ | $M$ | $t/(MV)^{1/3}$ | DENSITY2_TIES $t$, $M$, ratio |
|---|---|---|---|---|---|---|---|---|
| 6 | 1 | 3 | 4,608 | 30 | 33 | 1,028,707 | 0.0545 | 31, 2,168,462, 0.0399 |
| 6 | 2 | 3 | 4,608 | 54 | 66 | 18,574,243 | 0.0415 | 62, 5.2·10¹³, 0.0003 |
| 6 | 4 | 3 | 9,216 | 197 | 132 | 657,487,718 | 0.0253 | 124, 3.2·10¹⁴, 0.0003 |
| 6 | 8 | 3 | 9,216 | 310 | 264 | 4,899,354,323 | 0.0259 | 248, 1.5·10¹⁵, 0.0004 |
| 8 | 1 | 3 | 8,192 | 26 | 61 | 1,214,573 | 0.0715 | 59, 2,325,458, 0.0557 |
| 8 | 2 | 3 | 65,536 | 55 | 122 | 167,475,006 | 0.0277 | 118, 5.9·10¹³, 0.0004 |
| 8 | 4 | 3 | 32,768 | 181 | 244 | 1,806,499,592 | 0.0250 | 236, 3.7·10¹⁴, 0.0004 |
| 10 | 1 | 3 | 12,800 | 30 | 97 | 1,889,511 | 0.0785 | 95, 2,684,810, 0.0684 |
| 10 | 2 | 3 | 51,200 | 58 | 194 | 131,923,732 | 0.0381 | 190, 7.9·10¹³, 0.0004 |
| 10 | 4 | 3 | 204,800 | 179 | 388 | 10,258,329,740 | 0.0179 | 380, 5.0·10¹⁴, 0.0005 |

The log has the exact DENSITY2_TIES values, computed by `density2_ties.make_helper_host` with its $g$ (2 for $L\le8$, else $\max(2,\lfloor L/23\rfloor)$). The ordinary table has $T=L^2$ and $V=L^3$.

The largest initial load of a non-mark pair, by class (from the log): cross-pool $\le4$; wheel pairs at two positions $\le25$; wheel–region $\le12$; region $\le25$; wheel pairs at one position $=T-1$. Cross-pool four-sets are therefore far from binding at these sizes. What rejects small $P$ is the within-pool wheel load.

## Why the ratio is flat ([heuristic])

Write $\mathrm{width}_j\approx(2S_j+1)P$ when the wheel block dominates, which holds at $k\ge2$ here.

- **$S\propto k$.** The $15k$ label differences are pairwise disjoint, and random rulers spread them over $[1,S]$, so $S\approx ck$. The rows give $S/k\approx27$–$49$.
- **$P$ does not grow with $k$.** A wheel pair at difference $\delta$ in pool $j$ gets one 2+2 cross-pool four-set for each pair of another pool at difference $\delta$. Pool $j'$ has about $36w^2/(2S_{j'}P)$ such pairs for a typical $\delta\le 2S_{j'}P$. Summed over the $k-1$ other pools, that is about $18w^2(k-1)/(SP)\approx 18w^2/(cP)$, independent of $k$. In the rows, the same $P$ passes at $L=6$ for $k=4$ and $k=8$, but at $L=10$ the search needed $4\times$ larger $P$ at $k=4$ than at $k=2$. The measured cross-pool loads stay $\le4$, though, so that is not cross-pool pressure.
- **So $M\approx R\cdot\max a_j\approx 2(2S P)\cdot 2k^2\approx 8ck^3P$ and $t=kw$.** Then $t^3/(MV)\approx w^3/(8cPV)$, with no factor that grows in $k$. DENSITY2 has $M\approx 2s_kW_0\cdot2k^2$ with $s_k\approx k\log k$. That gives the extra $\log k$ inside the cube root. Here the role of $s_k$ is played by $S\propto k$, because a label difference rather than a dilation names the pool.

**Dependence on $L$.** If the within-pool load forces $P\approx c'T$, then $t^3/(MV)\approx T^2/(c'V)\to L/c'$ in the ordinary table. Observed $P/T$ is 128–512 and grows with $L$ at $k=2$ (128, 256, 512), which roughly cancels that. The grid is coarse (a factor 2 in $P$ moves the ratio by $2^{1/3}$), and three $L$ values cannot separate $L^{\pm1/3}$ from a constant. "Flat in $L$" above is a statement about these rows, not an asymptotic claim.

## Caveats

- **Finite size.** DENSITY2_TIES's $k\ge2$ rows scale by primes above $W_0$, so their $M$ is about $W_0^2k^2$. That is why their ratio is ~100× smaller here. Its $(\log m)^{-1/3}$ only shows once $k\log k\gg W_0$, which no exact replay reaches. The same-$(L,k)$ comparison therefore favours this layout for reasons that have nothing to do with the log.
- **At $k=1$** the record region dominates $M$ and both layouts are one pool. The difference there (0.0545 vs 0.0399 etc.) comes from the smaller random $D$ and region.
- **The search is not $M$-optimal.** It takes $h$ first and $P$ on a factor-2 grid.
- **Overlap.** slate-heron's DENSITY4-negative (t-4d24b069fd, under review) studies the dilation side of the same question.

## [open]

- **Whether the ratio is flat in $L$.** The $k=4$ column falls at $L=10$, and a finer $P$ grid or several layout seeds per row would be needed to tell a trend from draw noise.
- **The final table** ($L=4,5,6$, $k\in\{1,2\}$). At $L=4$, $k=1$ the search needed $P=2^{18}$ at $h=3$ for the initial loads. There the lex replay failed the marks-only or certificate test, with end vertex loads 805 and 694, far below $V=65536$. It then moved to $h=4$ and had not finished after 5 minutes. The final table's larger $T$ against the same 10 marks seems to need far larger $P$; this was not pursued. A single DENSITY2_TIES final pool at $L=6$ already has 4.7M four-sets. Nothing here is claimed about the final table.
- **A proof that $P=O(T)$ and $S=O(k)$ suffice for all $k$**, which would turn the heuristic into a bound $t=\Theta((MV)^{1/3})$ for this layout. [DENSITY4_PROOF](DENSITY4_PROOF.md) proves $S\le150k$ for greedy rulers and shows that the cross-pool load carries a $\ln k$ factor in this layout. [DENSITY4_WHEEL](DENSITY4_WHEEL.md) shows that the rejections come from wheel rows centred on two 3-APs of the random positions, so here $P^*$ grows like $w^{5/2}$ (upper bound proved by a first moment, lower side [heuristic]), not like $O(T)$.

## Reproducing

`python3 density4_random.py > density4_random.log` (assertions must be on). Per-row times go to stderr, so the log is deterministic. **Runtime: 8 min 3 s wall on one core, peak 1.52 GB** (the slowest rows are $L=6$, $k=8$ at 149 s and $L=10$, $k=4$ at 118 s). Two independent runs gave byte-identical logs (sha256 `58e92f164d83b66b…`). `python3 density4_random.py L table k [seed]` runs one row.
