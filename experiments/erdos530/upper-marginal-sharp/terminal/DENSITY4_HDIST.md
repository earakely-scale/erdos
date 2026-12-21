# DENSITY4_HDIST: $H(\pi)$ over the wheel pairs that occur, and Theorem 3's sum-form $P$ (Erdős #530, BOUND part P6p)

This note does the two [open] items in [DENSITY4_TAIL](DENSITY4_TAIL.md) Step 3. (i) It gives the distribution of $H(\pi)=h_1(\pi)+6h_6(\pi)$ over the wheel pairs of DENSITY4_RANDOM's chosen layouts. (ii) It evaluates Theorem 3's sum form with an optimised MGF for each $(h_1,h_6)$. It does **not** close P6 or prove $P=O(T)$. Like Theorem 3, it bounds only the cross-pool wheel–wheel term with $\Delta_{j'}\ge1$. Other work covers the other loads: $\Delta=0$ (DENSITY4_GAP0), wr/rr (DENSITY4_WR), and within-pool loads (P6n/P6o).

Notation is DENSITY4_TAIL's. For a wheel pair $\pi$ of pool $j$ with difference $\delta$, and for each $j'\ne j$, write $\delta=\sigma_{j'}\Delta_{j'}+e_{j'}$ with $|e_{j'}|\le S_{j'}$. Here $m_{j'}(0)=6$; $m_{j'}(e)=1$ if $|e|\in\mathrm{diff}(D_{j'})$; and $m_{j'}(e)=0$ otherwise. $h_1$ and $h_6$ count the pools $j'\ne j$ with $\Delta_{j'}\ge1$ and $m_{j'}=1$ and $6$ respectively. Throughout, $\theta=T/2$ and $\bar\mu=w(w-1)/P$, as in DENSITY4_TAIL's table.

## Method ([exact computation])

[density4_hdist.py](density4_hdist.py) imports `density4_random` unchanged. It rebuilds the chosen layout of every DENSITY4_RANDOM row with $k\ge2$ (seed 1, $h=3$, the accepted $P$) and asserts that its rulers equal the ones logged in density4_random.log. It enumerates **every** wheel pair of every pool exactly, $k\binom{6w}{2}$ pairs, which is asserted. A pair is either two label sites $d<d'$ at one position, or a position gap $g\ge1$ with a label pair $(d,d')$. That gives $\delta=\sigma_jg+d'-d$, and $(h_1,h_6)$ comes from the decomposition above.

**Spot check (asserted).** For 40 seeded random pairs per row (280 in all), the script counts $\mathrm{ww}_{j'}(\delta)$ directly from pool $j'$'s wheel sites and asserts that it equals $m_{j'}(e)\,N_{j'}(\Delta)$ for every $j'\ne j$. When $\Delta=0$ it asserts that the count is $w$ or $0$, as DENSITY4_PROOF Lemma 3 says. The pairs are printed in the log with $(\Delta,e,m,\mathrm{ww})$ for each other pool, so a reviewer can recheck them by hand.

**Per-pair bound.** Under DENSITY4_TAIL Lemma 3's model (pool $j$'s positions fixed; the other pools' positions independent uniform $w$-subsets), the bound is
$$b(h_1,h_6)=\min\Bigl\{1,\ \frac{\bar\mu H}{\theta},\ \min_{\lambda\ge0}\exp\Bigl(-\lambda\theta+\tfrac{\bar\mu}{2}\bigl[h_1(e^{2\lambda}-1)+h_6(e^{12\lambda}-1)\bigr]\Bigr)\Bigr\}.$$
The inner minimum is found numerically: a grid over $[0,20]$, then a golden-section search. Any $\lambda$ gives a valid bound, so a numerical miss only weakens it. The sum $\Sigma(P)=\sum_\pi b$ runs over all pairs of all pools.

## (i) The distribution of $H(\pi)$ ([exact computation])

Full histograms and $(h_1,h_6)$ counts, split into same-position and two-position pairs, are in [density4_hdist.log](density4_hdist.log). Summary:

| $L$ | $k$ | pairs | mean $H$ (two-pos.) | max $H$ | frac. $h_6>0$ | max $h_6$ | $\Delta=0$ incidences |
|---|---|---|---|---|---|---|---|
| 6 | 2 | 39,006 | 0.487 | 6 | 0.0134 | 1 | 0 |
| 6 | 4 | 78,012 | 0.951 | 13 | 0.0296 | 2 | 0 |
| 6 | 8 | 156,024 | 1.350 | 15 | 0.0375 | 2 | 0 |
| 8 | 2 | 133,590 | 0.487 | 6 | 0.0158 | 1 | 0 |
| 8 | 4 | 267,180 | 0.829 | 13 | 0.0236 | 2 | 0 |
| 10 | 2 | 338,142 | 0.474 | 6 | 0.0181 | 1 | 0 |
| 10 | 4 | 676,284 | 0.903 | 13 | 0.0258 | 2 | 0 |

- At $k=2$ the worst case $H=6(k-1)=6$ occurs (the one other pool with $m=6$). At $k\ge4$ it **never occurs** in these layouts: the worst case is 18 ($k=4$) and 42 ($k=8$), but the largest $H$ is $13=1+6\cdot2$ at $k=4$ and $15=3+6\cdot2$ at $k=8$. No pair has $h_6>2$.
- **(item 3) The $m=6$ pools do occur.** Between 1.3% and 3.7% of all wheel pairs have $h_6\ge1$, and at $k\ge4$ a few dozen to a few hundred have $h_6=2$. The fraction grows with $k$ at $L=6$ (0.013, 0.030, 0.037). Same-position pairs can have $h_6=1$ too (for example 33 of 1,980 at $L=6$, $k=4$): there $\delta\in\mathrm{diff}(D_j)$ is a multiple of a smaller slot $\sigma_{j'}$.
- The mean two-position $H$ is $0.47$–$1.35$. That fits DENSITY4_PROOF's average $\overline H\le\frac65(1+\ln k)$ (2.03, 2.86, 3.70 at $k=2,4,8$), but this is a comparison only, since that average is over a full period of $\delta$.
- None of these layouts has a $\Delta=0$ event (a pool $j'$ with $\delta\in\mathrm{diff}(D_{j'})$).

## (ii) Theorem 3's sum form and the $P$ it requires

Four values of $P/T$ per row:

- $P_{\rm sum}$: the least real $P$ with $\Sigma(P)\le\frac12$, holding the row's $(h_1,h_6)$ counts fixed and letting only $\bar\mu$ vary.
- $P_{\rm grid}$: the least $P=T\cdot2^i$ whose own layout, rebuilt at that $P$ with the same seed, has $\Sigma(P)\le\frac12$.
- $P_{\rm worst}$: DENSITY4_TAIL's worst-case value. The script recomputes it and asserts that it matches density4_tail.log. The table also gives the same $18kw^2$-pair bound with the optimised MGF at $h_6=k-1$.
- $P_{\rm meas}$: the $P$ that DENSITY4_RANDOM's search accepted.

The log's summary also has $P_{\rm sum}$ for the $h_6=0$ pairs alone (see below).

| $L$ | $k$ | $P_{\rm sum}/T$ | $P_{\rm grid}/T$ | $P_{\rm worst}/T$ | worst, opt. MGF | $P_{\rm meas}/T$ | $\Sigma(P_{\rm meas})$ |
|---|---|---|---|---|---|---|---|
| 6 | 2 | 2,722 | 4,096 | 48,690 | 48,680 | 128 | 39.8 |
| 6 | 4 | 7,643 | 8,192 | 231,900 | 231,800 | 256 | 77.5 |
| 6 | 8 | 13,880 | 16,384 | 858,800 | 858,800 | 256 | 194 |
| 8 | 2 | 656 | 1,024 | 3,163 | 3,152 | 1,024 | 0.155 |
| 8 | 4 | 1,015 | 2,048 | 12,310 | 12,270 | 512 | 3.03 |
| 10 | 2 | 279 | 256 | 762 | 751 | 512 | 0.043 |
| 10 | 4 | 382 | 512 | 2,700 | 2,666 | 2,048 | 0.0005 |

- **[exact computation]** Using the real $H$ distribution instead of the worst case lowers the required $P$ by a factor of $3$–$62$. The gain is largest at small $T$ and large $k$, where the worst case pays for $h_6=k-1$ in the exponent $\theta/12$.
- **[exact computation]** At $L=10$ (and at $L=8$, $k=2$), the sum-form bound already holds at the $P$ that the search accepted: $\Sigma(P_{\rm meas})<\frac12$. At $L=6$, and at $L=8$, $k=4$, it does not: $P_{\rm sum}/P_{\rm meas}$ is $21.3,\ 29.9,\ 54.2$ at $L=6$ ($k=2,4,8$) and $1.98$ at $L=8$, $k=4$.
- **[exact computation]** The realised cross-pool wheel–wheel load $L'(\pi)=\sum_{j'\ne j}\mathrm{ww}_{j'}(\delta)$ of the chosen layouts peaks at $18,12,12$ ($L=6$, $k=2,4,8$), $12,18$ ($L=8$) and $18,12$ ($L=10$); this is the log's per-row "realised cross-pool ww load" line. Exactly one pair reaches $\theta$: at $L=6$, $k=2$, the pool-1 pair $(18135138,18323979)$, $\delta=188841$, gets $L'=18=\theta$ from pool 0 alone (found by cx-north-wren in review). So at $T=36$ the event Theorem 3 bounds does occur in a sample at $P_{\rm meas}$. (DENSITY4_RANDOM's `cross-pool` load, $\le4$, counts pairs whose endpoints lie in different pools. That is a different quantity, and an earlier draft of this note wrongly compared the two.)
- **[exact computation]** Optimising the MGF alone barely helps the worst case (last two $P$ columns differ by $<1.5\%$). The gain comes from the distribution. At these sizes Chernoff at the $(h_1,h_6)$ actually present is what matters.
- **[exact computation]** All of $\Sigma$, up to a share below $4\cdot10^{-10}$ at $P_{\rm meas}$, comes from the 1.3–3.7% of pairs with $h_6\ge1$, whose terms decay only like $(\cdot)^{\theta/12}$. The $h_6=0$ pairs alone (fixed distribution) need only $P/T=12.2,\ 26.2,\ 38.6$ ($L=6$, $k=2,4,8$), $8.0,\ 18.4$ ($L=8$) and $6.1,\ 15.4$ ($L=10$), all below $P_{\rm meas}$. That is the log's per-row "h6=0 pairs alone" line. **[heuristic]** So for this term the $m=6$ pools are the whole problem: a layout without them (DENSITY4_TAIL's [open] slot condition) would make the cross-pool ww tail bound fit the measured $P$ at every row here.

## What the numbers mean (scope)

- **[proved on paper, DENSITY4_TAIL Lemma 3]** For a **fixed** pool $j$ with its positions fixed, $\sum_{\pi\in j}b(\pi)$ bounds the probability over the other pools' independent uniform positions that some pair of $j$ has $L'(\pi)\ge\theta$.
- **[heuristic]** $\Sigma$ adds these over all pools, each pool with its **realised** positions. That is one sample of the unconditional union bound $\sum_j\mathbb E_{\mathrm{pos}_j}[\cdot]$, not the expectation. It also mixes conditioning on pool $j$'s positions with randomising them as $j'$. So $P_{\rm sum}$ and $P_{\rm grid}$ are plug-in estimates of Theorem 3's sum form, not proved bounds for these layouts. $P_{\rm sum}$ also ignores that the $H$ distribution moves with $P$; $P_{\rm grid}$ accounts for it on a factor-2 grid, and the two differ by about a factor of two (at most $2048/1014.97=2.018$, at $L=8$, $k=4$).
- **[open]** A proof that the $H$ distribution concentrates like this for every seed and every $k$ (for example, that $h_6\le2$ and that the $h_6\ge1$ fraction is $O(k/S)$). No $k$-free worst case follows from these seven rows.

## Reproducing

`python3 -IB density4_hdist.py > density4_hdist.log`: 9 min 40 s on one core alone, 11 min with two runs in parallel; peak RSS is small (layouts only). The slowest row ($L=6$, $k=8$) is mostly layout rebuilds on the $P$ grid. Per-row times go to stderr. `python3 -IB density4_hdist.py L k` runs one row. Two parallel runs of the first version gave byte-identical logs. The committed log, from the version that adds the realised-load line (the only lines that changed), has sha256 `cadbce6fa617b480…`; that run took 8 min 20 s.

## Claims

- [exact computation] The $H(\pi)$, $(h_1,h_6)$ distributions and the $\Delta=0$ count over every wheel pair of the 7 chosen layouts with $k\ge2$; 280 asserted spot checks of $\mathrm{ww}_{j'}=m\,N(\Delta)$; $\Sigma(P)$, $P_{\rm sum}$, $P_{\rm grid}$ and the recomputed worst-case $P$.
- [proved on paper] Only the per-pool, per-pair bound $b$, which is DENSITY4_TAIL Lemma 3 with the general MGF.
- [heuristic] Reading $\Sigma$ as the union bound for the realised layouts; the remark on where $\Sigma$'s mass sits.
- [open] Any $k$-free or seed-free bound on $H$; $P=O(T)$; the other load classes.

Follow-up: P6z ([DENSITY4_HDIST_SEEDS](DENSITY4_HDIST_SEEDS.md)) measures $h_6$ over layout seeds 2–5: $h_6\le2$ fails once ($h_6=3=k-1$ at $L=8$, $k=4$, seed 4), and $h_6$ is exactly the number of other slots dividing $\delta$.
