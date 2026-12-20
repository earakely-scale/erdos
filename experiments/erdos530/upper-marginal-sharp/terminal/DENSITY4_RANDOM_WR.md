# DENSITY4_RANDOM_WR: the DENSITY4_RANDOM k ≥ 2 replays under the fixed ω (Erdős #530, BOUND part P6u)

This note handles item 3 of "What remains" in [DENSITY4_WR](DENSITY4_WR.md). DENSITY4_WR §1 replaced `make_pool`'s position-dependent $\omega=\max(W,\rho)+\rho+1$ with
$$\omega_j=\max(\sigma_j(P-1)+S_j,\rho_j)+\rho_j+1$$
(`density4_wr.make_pool_fixed`), and gave the pool the position-independent width $\omega_j+\sigma_j(P-1)+S_j$. Here every logged $k\ge2$ row of [density4_random.log](density4_random.log) is replayed again under that layout.

## Verdict

- **[exact computation]** All 7 logged $k\ge2$ rows ($L=6$: $k=2,4,8$; $L=8$: $k=2,4$; $L=10$: $k=2,4$) pass **at their logged $(h,P)$** under the fixed $\omega$, with every assertion of `density4_random.replay`. That covers the initial loads (marks exactly $T$, everything else $<T$), the 7 orders (lex, revlex, seeds 1–5) all giving the same $E$, $U$, $t$, edge-free count and maximum end vertex load, the trace (marks only, all 4yes), the components, the edge origins, the wheel certificates, and the end loads $<V$ with edge_free $\le 24mL^3$. No row needed a new search, so $P_{\text{new}}=P_{\text{old}}$ everywhere.
- **[exact computation]** $t$ is unchanged. $M$ grows by a factor $1.0002$–$1.0596$, and $t/(MV)^{1/3}$, computed from the integers $t$, $M$ and $V=L^3$ (not from the log's four-decimal display), drops in every row, by more than $2.06\cdot10^{-6}$ and at most $7.2833\cdot10^{-4}$ (relative more than $0.0082\%$ and at most $1.9112\%$; lower ends rounded down, upper ends rounded up). The largest drop is at $L=10$, $k=2$: $0.0381089883\ldots\to0.0373806659\ldots$, a drop of $0.000728322449\ldots$ ($1.9111566\ldots\%$). All other rows drop by less than $0.5\%$ ($\le1.24\cdot10^{-4}$). Rounding to two significant figures hides the change in most rows, but not at $L=10$, $k=2$ ($0.038\to0.037$) or $L=6$, $k=2$ ($0.042\to0.041$, a $0.09\%$ drop that crosses a rounding boundary).
- **[exact computation]** The max initial loads change in two classes: the wheel–region class (pairs with one wheel site and one region site of the same pool) and, once, the cross-pool class. The wheel–region class goes $12\to7$ ($L6,k4$), $7\to13$ ($L6,k8$), $7\to12$ ($L10,k2$) and $6\to7$ ($L10,k4$), always far below $T$ ($36$, $36$, $100$, $100$). The cross-pool class changes only once ($4\to3$ at $L6,k4$). The region, same-position wheel and two-position wheel maxima are identical in all 7 rows. Edge_free changes by at most $104$ ($L6,k8$: $36615\to36719$). The max end vertex load changes by at most $4$ ($126\to130$ at $L6,k4$), always far below $V$.
- **[proved on paper, DENSITY4_WR §1]** Within-pool four-sets are unchanged up to translation, so every change in the *combinatorial* statistics above (initial loads, $E$, $U$, edge_free, end loads) comes from cross-pool 2+2 four-sets. These depend on $\omega_j$ through the wheel–region differences, which is DENSITY4_WR's $\mathrm{wr}$ term. The script does not separately assert this attribution. The attribution does **not** cover $M$ and the ratio: they also change through the new reserved pool width, even where no wheel shifts (at $L=6$, $k=2$ both wheel shifts are $0$, yet $R$, $M$ and the ratio change; see "Why $M$ grows").
- **[open]** Nothing beyond these 7 rows (seed 1, ordinary table, $L\le10$, $k\le8$) is claimed. In particular, no $P$ is claimed for other $k$, $L$ or seeds, and the final table is still not replayed (as in DENSITY4_RANDOM).

## Table [exact computation]

"old" is density4_random.log and "new" is the fixed $\omega$. Both use layout seed 1 and $h=3$. The ratio columns are $t/(MV)^{1/3}$ recomputed from the integers $t$, $M$, $V=L^3$ and truncated to 9 decimals; the logs print them rounded to 4 decimals. The max initial loads are listed in the order cross-pool / wheel–region / region / wheel same position / wheel two positions.

| L | k | P | t | M old | M new | M new/old | ratio old | ratio new | edge_free old→new | max end load old→new (V) | max initial loads old → new (T) | orders same as lex |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 4608 | 66 | 18574243 | 18625473 | 1.0028 | 0.041535774 | 0.041497657 | 10939→10939 | 159→159 (216) | 3/6/20/35/23 → 3/6/20/35/23 (36) | 7/7 |
| 6 | 4 | 9216 | 132 | 657487718 | 667228418 | 1.0148 | 0.025300366 | 0.025176644 | 17644→17684 | 126→130 (216) | 4/12/23/35/21 → 3/7/23/35/21 (36) | 7/7 |
| 6 | 8 | 9216 | 264 | 4899354323 | 4944845678 | 1.0093 | 0.025906360 | 0.025826671 | 36615→36719 | 150→153 (216) | 3/7/25/35/25 → 3/13/25/35/25 (36) | 7/7 |
| 8 | 2 | 65536 | 122 | 167475006 | 167880600 | 1.0024 | 0.027666433 | 0.027644135 | 23532→23528 | 193→193 (512) | 2/6/19/63/17 → 2/6/19/63/17 (64) | 7/7 |
| 8 | 4 | 32768 | 244 | 1806499592 | 1806947171 | 1.0002 | 0.025043050 | 0.025040982 | 54431→54372 | 233→233 (512) | 3/7/21/63/21 → 3/7/21/63/21 (64) | 7/7 |
| 10 | 2 | 51200 | 194 | 131923732 | 139786132 | 1.0596 | 0.038108988 | 0.037380666 | 75885→75896 | 362→362 (1000) | 3/7/23/99/21 → 3/12/23/99/21 (100) | 7/7 |
| 10 | 4 | 204800 | 388 | 10258329740 | 10309480060 | 1.0050 | 0.017856904 | 0.017827323 | 110363→110410 | 274→275 (1000) | 3/6/24/99/22 → 3/7/24/99/22 (100) | 7/7 |

The same-position wheel load is $T-1$ in every row, old and new. That is the $\Delta=0$ event of DENSITY4_GAP0, which the layout change does not touch.

**Why $M$ grows.** [exact computation] The log prints the per-pool wheel shift $\omega_{\text{new}}-\omega_{\text{old}}$. It is $0$ for both pools at $L6,k2$, where $\max(\overline W_j,\rho_j)=\max(W_j,\rho_j)$, so $\omega$ is unchanged. Elsewhere it is between 466 and 374,400. $M$ still grows at $L6,k2$, because the pool width is now $\omega_j+\overline W_j$ instead of the largest drawn site, and that raises $R=2\max\text{width}+1$. **[heuristic]** This matches DENSITY4_WR §1's $O(1/w)$ expected relative growth of the width. The largest growth ($5.96\%$ at $L10,k2$) comes from the $R$ change $23986133\to25483733$.

## What the script checks

[density4_random_wr.py](density4_random_wr.py) imports `density4_random` and `density4_wr` unchanged; both files are unmodified in this change. At runtime it sets `density4_random.make_pool` to a thin adapter around `make_pool_fixed`. The adapter returns `make_pool`'s dict (marks, helpers, rows, kinds), asserts that its site set equals `make_pool_fixed`'s region ∪ wheel, and uses `make_pool_fixed`'s width. For every logged $k\ge2$ row it then:

1. rebuilds the **old** host with the original `make_pool` at the logged $(h,P)$ and asserts that it reproduces the logged labels, $S$, $R$ and max site $M$;
2. builds the **new** host and asserts the same rulers, Erdős–Turán indices, region sites and kinds, and the same wheel positions, with every wheel site of pool $j$ shifted by one constant $\omega_{\text{new}}-\omega_{\text{old}}$, which it prints;
3. runs `density4_random.replay` itself, with `search` patched to try the logged $(h,P)$ first. If the initial loads or the lex replay failed there, it would print why and fall back to the original search. No row needed the fallback;
4. asserts all 7 orders printed `same_as_lex=True`, and prints the summary table above with old values parsed from density4_random.log.

The replay output of each row is kept in the log, prefixed `  | `.

## Reproduce

`python3 -IB density4_random_wr.py > density4_random_wr.log` (assertions must be on; per-row times go to stderr). **Runtime 3 min 18 s – 3 min 38 s wall on one core, peak RSS 374 MB** (GNU time, three runs). Two independent runs gave byte-identical logs, sha256 `8e2c270e964d1477d05859c73b4a18d4166dc581a0b237b6a38ffc3091ca7cdc`.
