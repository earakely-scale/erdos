# DENSITY4_SLOT: the common-slot layout σ = 2S_max+1 (Erdős #530, BOUND part P6q)

[DENSITY4_GAP0](DENSITY4_GAP0.md) §3 proves that giving every pool the common wheel slot $\sigma=2S_{\max}+1$, instead of $\sigma_j=2S_j+1$, makes the $\Delta=0$ cross-pool event impossible for every $P$. It left open what this does to $M$, the other loads and $t/(MV)^{1/3}$ of [DENSITY4_RANDOM](DENSITY4_RANDOM.md). This note builds that layout and measures it.

Summary:

- **[proved on paper]** At the same $(h,P)$ and seed, $M_{\rm common}\le3\lambda M_{\rm pool}$ with $\lambda=(P-1)/\max\mathrm{pos}_{j^*}$, where $j^*$ is the pool with $S_{j^*}=S_{\max}$. So the ratio drops by at most a factor $(3\lambda)^{1/3}$. Under the uniform-position model, $\lambda\le2$ except with probability $\le2^{-w}$, so the factor is $\le6^{1/3}\approx1.82$ (§2).
- **[exact computation]** At the logged $(h,P)$ of all 10 rows of density4_random.log, $M$ is **unchanged in 9 rows** and $1.68\%$ larger in one ($L=10$, $k=2$; ratio $\times0.9945$). Every common-slot layout has **0 $\Delta=0$ events** (asserted). The cross-pool and region loads stay within $\pm2$ of the per-pool values. The wheel–region maximum drops in every $k\ge2$ row (e.g. 12→2 at $L=6$, $k=4$). The two-position wheel maximum rises by 0–4. 9 of 10 layouts pass density4_random's acceptance test; $L=6$, $k=8$ fails the lex replay (§3a).
- **[exact computation]** Rerunning density4_random's search (same $h$ and $P$ grids) with the common slot gives the same $P$ in 6 rows. It gives a **smaller** $P$ in 3 rows ($L=8$, $k=2$: $P/4$, ratio $\times1.57$; $L=8$, $k=4$ and $L=10$, $k=4$: $P/2$, ratio $\times1.29$ and $\times1.30$). It gives a larger $P$ in 1 row ($L=6$, $k=8$: $2P$, ratio $\times0.82$) (§3b).
- **Answer to the task's question.** The wider wheel blocks cost **no measurable factor in $M$ at fixed $P$** (≤1.7% here; ≤$3\lambda$ proved). In the ratio, the effect of the slot change is dominated by the change in the least accepted $P$: in 3 of 4 rows where $P$ moved, it moved down. That $P$ (and so the ratio) is set by the within-pool and cross-pool loads, not by the block widths. Whether the common slot lowers the needed $P$ in general is **[open]**. The data are one seed per row on a factor-2 grid of $P$.

## 1. The layout

`density4_slot.py` imports density4_random unchanged. `make_pool_slot` is a **copy** of `density4_random.make_pool` in which only the line `slot = 2 * S + 1` becomes `slot = sigma` (plus an assertion `slot >= 2S+1`). `make_host_common` first calls the unmodified `density4_random.make_host` to read $S_{\max}$. It then calls it again with `make_pool` pointed at the copy, with $\sigma=2S_{\max}+1$. The slot enters no random draw: labels, wheel positions and record regions are drawn by the same calls in the same order. So the common-slot host has the same labels, $S_j$ and wheel positions as the per-pool host with the same arguments (**asserted**). The pool-relative record regions are the same too, by the same argument (same draws in the same order), but this is **not asserted** by the script. Only the wheel rows $\omega+\sigma p+D_j$ move, and with them $\omega_j$, the pool widths, $R$ and $M$. Each pool's record region is unchanged. Pool $j^*$ is unchanged, because its slot was already $\sigma$.

$\Delta=0$ events are counted directly on the built host. For each pool $j$, each pair of its wheel rows and each of the 36 label pairs, the script checks whether the difference lies in $\mathrm{diff}(D_{j'})$ for some $j'\ne j$. This is the event of DENSITY4_GAP0 Lemma 3(i), counted on vertices rather than through $B_j$, which density4_gap0's `events()` derives from the per-pool $\sigma_j$. Every common-slot host built (part (a), and every candidate of part (b)) asserts the count is 0. GAP0 §3 proves this.

## 2. M at fixed (h, P)

**Proposition [proved on paper].** Fix $(L,k,h,P)$ and the seed. Let $M,R$ be the per-pool-slot values and $M',R'$ the common-slot values. Let $\lambda=(P-1)/\max\mathrm{pos}_{j^*}\ge1$. For $k\ge2$, $M'\le3\lambda M$; for $k=1$, $M'=M$.

*Proof.* In make_pool, with $W=\mathrm{slot}\cdot\max\mathrm{pos}+S$ and $\rho$ the region extent, the pool width is $f(W,\rho)=\max(W,\rho)+\rho+1+W$. Here $f$ is increasing in both arguments and $f(\lambda W,\rho)\le\lambda f(W,\rho)$ for $\lambda\ge1$. Positions and $\rho_j$ are the same in both layouts (§1). So $W'_j=\sigma\max\mathrm{pos}_j+S_j\le\sigma(P-1)+S_{\max}\le\lambda W_{j^*}$. Then
$$\mathrm{width}'_j\le\lambda f(W_{j^*},\rho_j)\le\lambda(2W_{j^*}+1+2\rho_j)\le\lambda(\mathrm{width}_{j^*}+\mathrm{width}_j)\le2\lambda\max_i\mathrm{width}_i=\lambda(R-1).$$
So $R'=2\max_j\mathrm{width}'_j+1\le2\lambda R$. Pools sit at $1+Ra_b$ with $R>2\,\mathrm{width}$ and increasing indices $a_b$, so $M=1+Ra_{k-1}+\mathrm{width}_{k-1}\ge1+Ra_{k-1}$. This gives $M'\le1+R'a_{k-1}+\lambda(R-1)\le\lambda\bigl(2(1+Ra_{k-1})+R\bigr)\le3\lambda M$, using $R\le Ra_{k-1}\le M$ since $a_{k-1}\ge1$ for $k\ge2$. For $k=1$ the only pool is $j^*$. $\square$

With $t$ and $V$ unchanged, $t/(M'V)^{1/3}\ge(3\lambda)^{-1/3}\,t/(MV)^{1/3}$. **[proved on paper, model assumption as in DENSITY4_GAP0 Thm 1]** If $\mathrm{pos}_{j^*}$ is a uniform $w$-subset of $\{0..P-1\}$, then $\lambda>2$ iff $\max\mathrm{pos}_{j^*}<(P-1)/2$, i.e. all $w$ positions lie among the $\lfloor P/2\rfloor$ sites $0,\dots,\lfloor P/2\rfloor-1$. So $\Pr[\lambda>2]=\binom{\lfloor P/2\rfloor}{w}/\binom Pw=\prod_{i<w}\frac{\lfloor P/2\rfloor-i}{P-i}\le2^{-w}$, and outside that event the factor is at most $6^{1/3}$. (Using the event $\max\mathrm{pos}<P/2$ with $\lceil P/2\rceil$ sites instead is wrong for odd $P$: $P=5$, $w=2$ gives $3/10>1/4$. All logged $P$ are even, where the two events agree.) The bound is far from what is measured. In the logged rows $j^*$ is the last pool, and its width already sets $R$ in all but one row ($L=10$, $k=2$, where pool 0's widened block becomes the widest).

## 3. The rows ([exact computation], density4_slot.log)

### (a) The logged $(h,P)$, layout seed 1

The per-pool values ($t$, $M$, ratio, loads) are parsed from density4_random.log. The ratio is recomputed from $t,M,V$ and asserted to match the log's 4 digits. All rows have $h=3$, and $t$ is the same in both layouts. Loads are the maximum initial pair loads per class of DENSITY4_RANDOM: cross-pool / region / wheel same position / wheel two positions / wheel–region.

| $L$ | $k$ | $P$ | $T$ | $V$ | $t$ | $\sigma$ (per-pool $\sigma_j$) | $M_{\rm pool}$ | $M_{\rm common}$ | ratio pool → common | loads per-pool | loads common | accepted |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 6 | 1 | 4,608 | 36 | 216 | 33 | 61 (61) | 1,028,707 | 1,028,707 | 0.0545 → 0.0545 | –/21/33/22/3 | –/21/33/22/3 | yes |
| 6 | 2 | 4,608 | 36 | 216 | 66 | 109 (57, 109) | 18,574,243 | 18,574,243 | 0.0415 → 0.0415 | 3/20/35/23/6 | 3/20/35/23/3 | yes |
| 6 | 4 | 9,216 | 36 | 216 | 132 | 395 (57…395) | 657,487,718 | 657,487,718 | 0.0253 → 0.0253 | 4/23/35/21/12 | 2/23/35/24/2 | yes |
| 6 | 8 | 9,216 | 36 | 216 | 264 | 621 (49…621) | 4,899,354,323 | 4,899,354,323 | 0.0259 → 0.0259 | 3/25/35/25/7 | 3/23/35/29/3 | **no**: lex replay fails |
| 8 | 1 | 8,192 | 64 | 512 | 61 | 53 (53) | 1,214,573 | 1,214,573 | 0.0715 → 0.0715 | –/20/63/24/4 | –/20/63/24/4 | yes |
| 8 | 2 | 65,536 | 64 | 512 | 122 | 111 (57, 111) | 167,475,006 | 167,475,006 | 0.0277 → 0.0277 | 2/19/63/17/6 | 2/19/63/17/3 | yes |
| 8 | 4 | 32,768 | 64 | 512 | 244 | 363 (63…363) | 1,806,499,592 | 1,806,499,592 | 0.0250 → 0.0250 | 3/21/63/21/7 | 3/21/63/24/2 | yes |
| 10 | 1 | 12,800 | 100 | 1000 | 97 | 61 (61) | 1,889,511 | 1,889,511 | 0.0785 → 0.0785 | –/21/99/30/5 | –/21/99/30/5 | yes |
| 10 | 2 | 51,200 | 100 | 1000 | 194 | 117 (57, 117) | 131,923,732 | **134,138,802** | 0.0381 → 0.0379 | 3/23/99/21/7 | 4/23/99/25/3 | yes |
| 10 | 4 | 204,800 | 100 | 1000 | 388 | 359 (57…359) | 10,258,329,740 | 10,258,329,740 | 0.0179 → 0.0179 | 3/24/99/22/6 | 3/23/99/23/4 | yes |

$M$ and $t$ are printed in full in density4_slot.log (lines `per-pool slot (log)` and `common slot`). The only change in $M$ is at $L=10$, $k=2$: $M$ rises from 131,923,732 to 134,138,802, i.e. by $2{,}215{,}070$ or $1.68\%$ (ratio $0.0381\to0.0379$, $\times0.9945$), because pool 0's widened wheel block becomes the widest pool and $R$ rises from 23,986,133 to 24,429,147. In the other 9 rows $M_{\rm common}=M_{\rm pool}$ exactly.

At $L=6$, $k=8$ the initial loads pass. The lex replay's end vertex load is 215 < $V=216$, so it fails the marks-only/wheel-certificate part of `lex_ok`. Which part fails is not printed. The per-pool $\Delta=0$ count recomputed on these seed-1 layouts is 0 in every row, as in DENSITY4_GAP0 §4.

### (b) Search for the least accepted $P$

This is `density4_random.search` unchanged, with `density4_random.make_host` pointed at the common-slot builder: $h$ ascending in its grid, then $P=T\cdot2^i$, $4\le i<12$. Every failed candidate is in the log. Note that a different $P$ is a different random draw (the seed string contains $P$), so rows with a changed $P$ compare different layouts, and their $M$ change is not a slot effect: e.g. at $L=6$, $k=8$ both layouts have $M=$ 4,899,354,323 at $P=9216$ (§3a), while 9,000,554,855 is the common-slot $M$ at $P=18432$. The same-$P$ comparison is §3a.

| $L$ | $k$ | $P$ per-pool → common | $M$ per-pool → common | ratio per-pool → common | ×ratio |
|---|---|---|---|---|---|
| 6 | 1 | 4,608 → 4,608 | 1,028,707 → same | 0.0545 → 0.0545 | 1 |
| 6 | 2 | 4,608 → 4,608 | 18,574,243 → same | 0.0415 → 0.0415 | 1 |
| 6 | 4 | 9,216 → 9,216 | 657,487,718 → same | 0.0253 → 0.0253 | 1 |
| 6 | 8 | 9,216 → **18,432** | 4,899,354,323 → 9,000,554,855 | 0.0259 → 0.0212 | 0.8165 |
| 8 | 1 | 8,192 → 8,192 | 1,214,573 → same | 0.0715 → 0.0715 | 1 |
| 8 | 2 | 65,536 → **16,384** | 167,475,006 → 43,395,919 | 0.0277 → 0.0434 | 1.5686 |
| 8 | 4 | 32,768 → **16,384** | 1,806,499,592 → 840,139,388 | 0.0250 → 0.0323 | 1.2907 |
| 10 | 1 | 12,800 → 12,800 | 1,889,511 → same | 0.0785 → 0.0785 | 1 |
| 10 | 2 | 51,200 → 51,200 | 131,923,732 → 134,138,802 | 0.0381 → 0.0379 | 0.9945 |
| 10 | 4 | 204,800 → **102,400** | 10,258,329,740 → 4,684,587,227 | 0.0179 → 0.0232 | 1.2986 |

The loads of the chosen common-slot layouts are in the log. The wheel–region maximum is 2–5 in every row, the two-position maximum 22–35 (still $<T$), cross-pool $\le4$.

**[exact computation, side check, not in the committed log]** In the per-pool search, the candidates rejected at the $P$ where the common slot succeeded have Δ=0 events. Counted with `density4_slot.gap0_events(density4_random.make_host(L, "ordinary", k, 3, P, 1))`: $L=8$, $k=2$, $P=16384$: 1 position pair; $L=8$, $k=4$, $P=16384$: 3; $L=10$, $k=4$, $P=102400$: 1. Also $L=8$, $k=2$ at the rejected $P=32768$: 1. **[heuristic]** These candidates were rejected at least partly because of the Δ=0 event, which puts load $\ge w$ on a two-position pair. This fits DENSITY4_GAP0 §4's selection-effect remark. Which rejected pairs are Δ=0 pairs was not checked.

## [open]

- Whether the common slot lowers (or raises) the least accepted $P$ in general. Here: 3 rows down, 1 up, 6 equal, one seed each.
- Why the wheel–region maximum drops. Plausibly, wider wheel steps move wheel differences away from region differences [heuristic]. Not analysed.
- The final table, other seeds, and every analytic load bound other than §2. DENSITY4_TAIL, DENSITY4_WR and DENSITY4_WRIN assume per-pool slots, and their constants were not rechecked for $\sigma=2S_{\max}+1$.

## Reproducing

`python3 -IB density4_slot.py > density4_slot.log` (assertions on; stdlib plus the sibling scripts that density4_random imports, all unchanged). Per-row times go to stderr. Wall time **20 min 34 s** on one core of a loaded host (load ~13 on 4 CPUs). Part (a) takes 2.9 min. Part (b) takes 17.7 min, of which $L=6$, $k=8$ is 7.3 min and $L=10$, $k=4$ is 3.9 min. Log sha256 `69337849f2378f86…`, 133 lines. All randomness is `random.Random(str)` as in density4_random, so the log is deterministic. One full run was made.
