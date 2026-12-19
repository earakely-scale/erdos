# DENSITY4_FINAL6: the final-table row $L=6$, $k=1$ (Erdős #530, BOUND part P6f)

Follow-up to [DENSITY4_SEEDS](DENSITY4_SEEDS.md) (P6c). P6c proved that the final-table row $L=4$ cannot certify any $W_5$ wheel: rule 1 removes each hub once it has $T_1=L\le5$ spokes. It named $L=6$ as the first final-table level where a wheel can survive rule 1, and did not run that row. This note runs it, with the same layout builder (density4_random's `make_host`, $h=3$, layout seed 1) and the same probe (`density4_seeds.final_probe`), unchanged. It does **not** claim anything about the asymptotics or about P6 as a whole.

## Measured cost (step 1: measure first)

The final table at $L=6$ has $T_1=6$, $T=16L^2=576$, $V=1024L^3=221184$ and $w=T-h=573$ wheels. P6a's estimate (4.7M four-sets for one DENSITY2_TIES pool) does not apply to these random-label pools. Here $|U|=3518$, and the block four-set count stays below 3.1M:

| $P$ | four-sets | bad pairs | build + loads | lex replay |
|---|---|---|---|---|
| $2^{20}$ | 3,011,916 | 45 | 38 s | — |
| $2^{21}$ | 2,737,983 | 15 | 31 s | — |
| $2^{22}$ | 2,606,297 | **0** | 34 s | 11 s |
| $2^{23}$ | 2,531,287 | 0 | 31 s | 11 s |

The first single-exponent measurement ($P=2^{21}$ alone) took 33 s at a peak of 1.9 GB. That is far below the task's wall of 40 min / 8 GB, so the row was run in full.

## Result

- **[exact computation]** At $P=2^{22}$ (the first power of 2 with bad pairs $=0$; $P/T\approx2^{12.8}$) the lex replay makes only rule-4 queries, exactly the 10 marks (rule counts $\{4{:}\,10\}$). There are **no** rule-1 queries: 0 on hubs, 0 on rims, 0 elsewhere. **573/573 hubs are alive and 573/573 wheels are certified.** The maximum end vertex load is $1474$ against $V=221184$, and edge-free four-sets number 960,904. At $P=2^{23}$ the replay is the same, with max end load 1343.
- **[exact computation]** The $P=2^{22}$ layout passes every per-order assertion of `density4_random.replay`, via `density4_seeds.verify`, under all seven orders (lex, revlex, seed:1–5). The rule-4 queries are exactly the marks, and the final live set is the target. The components are the wheels and the helper pairs, and each edge's origin is its mark. `wheel_cert_ok` holds, the end vertex loads are $<V$ and edge-free four-sets are $\le24mL^3$. All seven orders end in the same final $(E,U,t)$, with $|E|=5760$. Since $|U|=3518>$ `QUAD_CHECK_MAX` $=1400$, the brute-force cross-check of the block four-set index against `additive_quads` is skipped, as in P6a/P6c. Completeness of the index rests on DENSITY3 Lemma 1, which is trivial for $k=1$.
- **[exact computation]** $t=573$, $M=460{,}797{,}596$, so $t/(MV)^{1/3}=0.0123$. For comparison only: the ordinary-table row $L=6$, $k=1$ in density4_random.log gives $0.0545$. That row has $T=36$, $V=216$, $w=33$ and $P=4608=T\cdot2^7$, against $T=576$, $V=221184$, $w=573$ and $P\approx T\cdot2^{12.8}$ here. No trend in $L$ is claimed from one row.

So the obstruction of P6c Part 2 is exactly the $T_1\le5$ one. Once $T_1=6>5$, the same builder certifies every wheel in the final table, with no change other than a larger $P$.

## [open]

- Final-table rows at $L\ge8$, $k>1$ and other layout seeds were not run. The ratio's behaviour along the final table is untouched.
- Exponents between $2^{21}$ and $2^{22}$ (a factor-$\sqrt2$ grid as in P6c) were not scanned, so $0.0123$ need not be the best ratio for this seed.

## Reproducing

`python3 -IB density4_final6.py > density4_final6.log` (assertions on; exponents 20–23 by default; build, lex and verify times go to stderr). **Runtime: 5 min 48 s wall, peak RSS 3.7 GB** (measured with `/usr/bin/time -v`). A second run gave byte-identical output (sha256 `767b3452…98c1`). `python3 -IB density4_final6.py E1 E2 …` probes other exponents. density4_final6.py imports `final_probe` and `verify` from density4_seeds.py and `make_host`, `BlockRefiner` and `initial_loads` from density4_random.py, all unchanged. No existing log changes.

## The row $L=6$, $k=2$ (P6h)

Same builder, probe and verifier, with $k=2$ pools (`density4_final6.py --k 2`; the only code change is this CLI argument, and the default $k=1$ path is unchanged). $T_1=6$, $T=576$, $V=221184$, $w=573$ wheels per pool, $|U|=7036$.

| $P$ | four-sets | bad pairs | max cross-pool load | build + loads |
|---|---|---|---|---|
| $2^{20}$ | 6,521,518 | 135 | 5 | ≈85 s |
| $2^{21}$ | 5,692,821 | 30 | 4 | ≈90 s |
| $2^{22}$ | 5,321,187 | **0** | 3 | ≈90 s |
| $2^{23}$ | 5,120,808 | 0 | 3 | ≈76 s |

**Measure first [exact computation].** Before the row was run, $P=2^{21}$ alone took 2 min 29 s at a peak of 3.8 GB, and $P=2^{22}$ alone (probe, lex and the seven-order verify) took 5 min 34 s at 4.7 GB. That was below the task's wall (40 min / 8 GB), so the full row was run.

- **[exact computation]** The first power of 2 with bad pairs $=0$ is again $P=2^{22}$. As at $k=1$, the binding class is wheel same position (575 there, against 577–579 below). The lex replay makes only rule-4 queries, exactly the 20 marks (rule counts $\{4{:}\,20\}$), with no rule-1 queries on hubs, rims or elsewhere. **1146/1146 hubs are alive and 1146/1146 wheels are certified.** The maximum end vertex load is $1553$ against $V=221184$, and edge-free four-sets number 2,029,902. At $P=2^{23}$ the replay is the same, with max end load 1372.
- **[exact computation]** The $P=2^{22}$ layout passes every per-order assertion of `density4_random.replay` (via `density4_seeds.verify`) under all seven orders (lex, revlex, seed:1–5), with the same final $(E,U,t)$, $|E|=11520$.
- **[exact computation]** $t=1146$, $M=12{,}394{,}995{,}817$, so $t/(MV)^{1/3}=0.0082$. For comparison only: the $k=1$ row above gives $0.0123$, and the ordinary-table $L=6$, $k=2$ row in DENSITY4_SEEDS.md has median $0.0389$ over five seeds (range $0.0329$–$0.0405$). Doubling $k$ doubles $t$, but $M$ grows by a factor of about $26.9$. The ratio therefore falls by $(2^3/26.9)^{1/3}\approx0.67$ **[arithmetic on these two rows]**. No trend in $k$ or $L$ is claimed from them.

**[open]** Seeds 2–5 at $k=2$, a factor-$\sqrt2$ grid between $2^{21}$ and $2^{22}$, and $L\ge8$ were not run.

**Reproducing.** `python3 -IB density4_final6.py --k 2 > density4_final6_k2.log` (exponents 20–23). **Runtime: 14 min 05 s wall, peak RSS 7.7 GB** (`/usr/bin/time -v`). That figure was measured with a second copy running at the same time on a 4-core host; a single run should take less wall time. The second copy's output was byte-identical (sha256 `2f63fcf0…9bb7`). density4_final6.log ($k=1$) is unchanged.
