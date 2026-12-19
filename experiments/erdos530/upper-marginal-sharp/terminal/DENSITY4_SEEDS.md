# DENSITY4_SEEDS: layout seeds, a finer P grid, and the final table (Erdős #530, BOUND part P6c)

Follow-up to [DENSITY4_RANDOM](DENSITY4_RANDOM.md) (P6a). P6a's first [open] item asks whether $t/(MV)^{1/3}$ is flat in $L$. Its $k=4$ column fell at $L=10$ ($0.0253, 0.0250, 0.0179$), but each row there came from one layout seed on a factor-2 grid of $P$ values. This note reruns the $k=2$ and $k=4$ rows with five layout seeds and a factor-$\sqrt2$ grid, and settles the final-table row $L=4$, $k=1$ as a negative. It does **not** claim the asymptotics and does not close P6.

- **[exact computation]** All 30 rows ($L=6,8,10$; $k=2,4$; layout seeds 1–5) find a layout on the grid. Every chosen layout passes all of P6a's per-order assertions under lex, revlex and seed:1–5.
- **[exact computation]** For seed 1, the even-step scan (exactly P6a's grid and search order) reproduces P6a's table: the same $h$, $P$, $t$ and $M$ in all six rows (asserted in the script).
- **[exact computation]** **The sharp L=10, k=4 drop does not survive the seeds.** The five seeds give $0.0193$–$0.0255$ (median $0.0248$) against P6a's single $0.0179$. Seed 1 alone gives $0.0248$ on the fine grid. The $k=4$ medians are $0.0292, 0.0273, 0.0248$ at $L=6,8,10$: a mild decline, smaller than the seed spread (up to a factor $\approx1.45$ within one row). The $k=2$ medians ($0.0389, 0.0509, 0.0484$) show no decline. Whether the ratio is flat in $L$ stays [open].
- **[exact computation, proved on paper]** **Final table, $L=4$, $k=1$: impossible for this construction, at every $P$, $h$ and seed.** See below.

## Part 1: seeds and the finer grid ([exact computation])

[density4_seeds.py](density4_seeds.py) imports density4_random's builders (`make_host`, `BlockRefiner`, `initial_loads`, `lex_ok`) unchanged.

- **Grid.** $P_j=\lfloor T\cdot2^{4+j/2}\rfloor$ for $j=0,\dots,14$. The even steps are P6a's grid $T\cdot2^i$, $4\le i<12$. $h$ runs over P6a's `HH_GRID`.
- **Search.** For each $(L,k,\text{seed})$, scan $h$ ascending and then $j$ ascending. Each candidate is logged as `load:n` (n pairs with a wrong initial load), `lex(maxload=…)` (loads are right, but the lex replay fails marks-only / certificate / end loads), or `pass`. The first `pass` is chosen. Layout seed $s$ enters `Random("density4:L:table:k:hh:P:s")` exactly as in P6a, so a different $P$ is a different draw.
- **Assertions** on the chosen layout, copied from `density4_random.replay`, hold under all seven orders. The rule-4 queries are exactly the marks; the final live set is the target; the components are the wheels and helper pairs; each edge's origin is its mark; `wheel_cert_ok`; end vertex loads are $<V$; edge-free four-sets are $\le24mL^3$; the final $(E,U,t)$ is the same in every order.
- **Seed 1 versus P6a.** After the fine search, the even-step scan is completed from the same cached classifications (with extra candidates evaluated where needed). Its chosen $(h,P,t,M)$ is asserted equal to P6a's row.

| $L$ | $k$ | seed 1..5: $P/T$  | seed 1..5: $t/(MV)^{1/3}$ | min | median | max | P6a (seed 1, factor-2 grid) |
|---|---|---|---|---|---|---|---|
| 6 | 2 | 2^6.5, 2^6.5, 2^6.5, 2^7, 2^8 | 0.0389, 0.0405, 0.0396, 0.0381, 0.0329 | 0.0329 | 0.0389 | 0.0405 | 0.0415 |
| 6 | 4 | 2^7.5, 2^9, 2^6.5, 2^7.5, 2^8 | 0.0292, 0.0225, 0.0318, 0.0296, 0.0267 | 0.0225 | 0.0292 | 0.0318 | 0.0253 |
| 8 | 2 | 2^6.5, 2^8.5, 2^6.5, 2^6.5, 2^8.5 | 0.0509, 0.0366, 0.0523, 0.0509, 0.0383 | 0.0366 | 0.0509 | 0.0523 | 0.0277 |
| 8 | 4 | 2^8.5, 2^9, 2^7.5, 2^8.5, 2^9 | 0.0273, 0.0260, 0.0352, 0.0280, 0.0261 | 0.0260 | 0.0273 | 0.0352 | 0.0250 |
| 10 | 2 | 2^7.5, 2^9, 2^9, 2^8, 2^7.5 | 0.0501, 0.0365, 0.0387, 0.0484, 0.0549 | 0.0365 | 0.0484 | 0.0549 | 0.0381 |
| 10 | 4 | 2^9.5, 2^10.5, 2^9.5, 2^9.5, 2^11 | 0.0248, 0.0194, 0.0255, 0.0254, 0.0193 | 0.0193 | 0.0248 | 0.0255 | 0.0179 |

All 30 chosen layouts have $h=3$. $P/T$ is $2^{4+j/2}$ up to the floor. The log's SUMMARY also gives, for each grid value, how many seeds were tried there and how many failed. Almost all failures are initial-load failures. One lex failure (L=6, k=2, $P=2304$) appears in the whole table. For seed 1 those counts include the extra even-step candidates of the coarse rescan.

**Reading [exact computation on these rows; the trend is heuristic].** At $k=4$ the medians are $0.0292, 0.0273, 0.0248$ at $L=6,8,10$. The seed ranges are $[0.0225,0.0318]$, $[0.0260,0.0352]$ and $[0.0193,0.0255]$. P6a's $0.0179$ at $L=10$ was mostly the factor-2 grid. The same seed 1 passes at $P=T\cdot2^{9.5}$ on the fine grid with $0.0248$, against $T\cdot2^{11}$ and $0.0179$ on the coarse one. A mild decline of the median (about 15% from $L=6$ to $10$) remains. It is smaller than the seed spread at $L=8$. The median $P/T$ needed at $k=4$ doubles per step of $L$ ($2^{7.5},2^{8.5},2^{9.5}$), which would roughly offset $t^3/(MV)\propto T^2/(PV)$ only if it kept pace with $L$. Three $L$ values cannot tell a slow decline from a constant. At $k=2$ the medians are $0.0389, 0.0509, 0.0484$, with no decline.

## Part 2: the final table, $L=4$, $k=1$

`python3 density4_seeds.py final` writes [density4_final.log](density4_final.log). It measures $h=3$, seed 1 at $P=2^{16},2^{17},2^{18}$. The final table has $T_1=L=4$, $T=16L^2=256$, $V=1024L^3=65536$ and $w=253$.

| $P$ | four-sets | bad pairs | build + loads |
|---|---|---|---|
| $2^{16}$ | 800,566 | 105 | ≈15 s |
| $2^{17}$ | 648,130 | 15 | ≈15 s |
| $2^{18}$ | 562,696 | 0 | ≈15 s |

At $P=2^{18}$ the loads pass, and the lex replay (4 s) gives rule counts $\{1{:}\,253,\ 4{:}\,9\}$. All 253 rule-1 queries hit wheel hubs. Afterwards 0/253 hubs are alive and 0/253 wheels are certified. Only 9 of the 10 marks are queried, because the tenth mark's load falls below $T$ once the hubs go. The maximum end vertex load is 805, far below $V$. This matches P6a's report (end loads 805 and 694, lex fails).

**Why this is structural [proved on paper].** Rule 1 queries any vertex with at least $T_1$ neighbours, and removes it if it is not a target vertex. The certified wheel is $W_5$, whose hub has degree 5, and hubs are never target vertices (the target is the record marks). In the final table $T_1=L$. So for $L\le5$, a hub is removed as soon as the mark queries give it $L\le5$ spokes, before its wheel is complete, and no wheel can end certified. This holds for every $P$, every $h$ and every layout seed, and equally for DENSITY2_TIES's layout. The $h=4$ search that P6a left running was therefore not attempted. For this wheel the first final-table level with $T_1>5$ is $L=6$, where a single DENSITY2_TIES pool already has 4.7M four-sets (P6a); that row is not attempted here.

**Measured cost for reference.** Peak memory of the probe is 0.75 GB, and its total wall time is 49 s.

## [open]

- The asymptotics in $L$ and in $k$ (P6a's heuristic) are untouched. Five seeds per row only show that one-seed values on these rows carry a spread of about a factor 1.5.
- A final-table layout needs either $L\ge6$ or a certificate graph whose non-target vertices all have degree $<L$ (for $L=4$, max degree $\le3$).

## Reproducing

`python3 density4_seeds.py > density4_seeds.log` (assertions on; 4 worker processes; per-row times go to stderr). Output is printed in row order, so the log is deterministic. **Runtime: 18 min 18 s wall on 4 cores, peak 0.92 GB** (the $L=10$, $k=4$ rows take about 4–8 min each). An independent earlier run of the same script gave byte-identical output for its first 25 rows (the L=10, k=4 rows' RESULT lines also agree). L=12 was not run, because the $L=10$ rows already exceed 5 min. `python3 density4_seeds.py L ordinary k seed` runs one row. `python3 density4_seeds.py final > density4_final.log` runs the final-table probe (49 s, 0.75 GB; two runs byte-identical). density4_random.py and its log are unchanged.
