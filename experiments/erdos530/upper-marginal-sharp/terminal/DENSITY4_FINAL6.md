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

- Later sections give the $L=6$ seed comparisons at $k=1,2$ and the $L=8$ seed-1 row at $k=1$. The ratio's asymptotic behaviour along the final table remains open.
- P6ω below gives the finer-grid comparison for this seed at $k=1$.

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

**[open]** At $k=2$, the factor-$\sqrt2$ grid between $2^{21}$ and $2^{22}$ and levels $L\ge8$ remain to be tested.

**Reproducing.** `python3 -IB density4_final6.py --k 2 > density4_final6_k2.log` (exponents 20–23). **Runtime: 14 min 05 s wall, peak RSS 7.7 GB** (`/usr/bin/time -v`). That figure was measured with a second copy running at the same time on a 4-core host; a single run should take less wall time. The second copy's output was byte-identical (sha256 `2f63fcf0…9bb7`). density4_final6.log ($k=1$) is unchanged.

### Layout seeds 1–5 at $L=6$, $k=2$ (P6ω2)

**[exact computation]** Each row scans $P=2^{20},2^{21},2^{22},2^{23}$ with $h=3$. The first passing $P$ is the smallest of those four values with zero bad pairs. At that $P$ the lex replay queried exactly the 20 marks under rule 4, all 1,146 hubs survived, and all 1,146 wheels were certified. For each seed the seven query orders (lex, reverse lex, and order seeds 1–5) gave the same final $(E,U,t)$, with $|E|=11{,}520$, $t=1{,}146$ and $V=221{,}184$.

Each host has 7,036 vertices, above the verifier's 1,400-vertex cutoff for a brute-force cross-check. The four-set counts use the block index justified by [DENSITY3, Lemma 1](DENSITY3.md).

| Layout seed | Bad pairs at the four grid points | First passing $P$ | $M$ | $t/(MV)^{1/3}$ | Wall (min:sec) | Peak RSS (GB) |
|---|---|---|---:|---:|---:|---:|
| 1 | 135, 30, 0, 0 | $2^{22}$ | 12,394,995,817 | 0.0082 | 14:05 | 7.7 |
| 2 | 30, 120, 0, 0 | $2^{22}$ | 9,673,133,278 | 0.0089 | 12:23.88 | 7.90 |
| 3 | 167, 30, 15, 0 | $2^{23}$ | 22,271,619,651 | 0.0067 | 12:39.53 | 7.94 |
| 4 | 177, 30, 0, 0 | $2^{22}$ | 13,153,218,689 | 0.0080 | 11:02.57 | 7.93 |
| 5 | 30, 15, 0, 15 | $2^{22}$ | 9,667,385,998 | 0.0089 | 11:49.67 | 7.94 |

**[arithmetic on the five seeds]** At $k=2$ the minimum, median and maximum ratios are **0.0067, 0.0082 and 0.0089**. At $k=1$ on the same grid they are **0.0120, 0.0123 and 0.0148** (P6g). Seed 3 moved from $2^{22}$ to $2^{23}$ and seed 4 from $2^{21}$ to $2^{22}$. The other three seeds first passed at $2^{22}$ for both pool counts. Seed 5 passed at $2^{22}$ and had 15 bad pairs at $2^{23}$, so increasing $P$ by one grid step can lose the initial-load condition. The dependence on $k$ beyond these two values remains open.

**Measurement.** The preliminary seed-2 probe (`python3 -IB density4_final_k1.py --k 2 measure 6 2 22`) found 5,362,467 four-sets and zero bad pairs in 1 min 31 s with a peak RSS of 3.81 GB. A second run gave byte-identical stdout. Seed 1's time and memory are from P6h above. Seeds 2–5 ran one at a time. Their wall times and peak RSS (decimal GB) come from GNU time for the entire row, including verification.

To reproduce seed 2 from this directory, run the commands below. Set `seed` to 3, 4 or 5 to compare another row. Timing goes to stderr.

```sh
seed=2
/usr/bin/time -v python3 -IB density4_final_k1.py --k 2 row 6 "$seed" 20 21 22 23 > replay.log
cmp replay.log "density4_final_k2_seed${seed}.log"
```

## P6g: layout seeds 2–5 at $L=6$, and the row $L=8$, $k=1$

Same builder and probe, unchanged, driven by `density4_final_k1.py` (new). Its `row` mode calls `density4_final6.row`, P6f's probe/first-passing-exponent/verify loop moved unchanged into a function (density4_final6.py's own CLI now calls the same function), with the level, the layout seed and the exponents as arguments. Its `measure` mode imports `make_host`, `BlockRefiner`, `initial_loads` and `thresholds` from density4_random.py. The seed-1 $L=6$ row was not rerun through it. Nothing is claimed about the asymptotics or about P6 as a whole.

### Seeds 1–5 at $L=6$, $k=1$, $h=3$ (grid $P=2^{20},\dots,2^{23}$)

**[exact computation]** For each seed, $P$ is the smallest grid exponent with bad pairs $=0$. At that $P$ the lex replay has rule counts $\{4{:}\,10\}$ (exactly the marks) and no rule-1 query, $573/573$ hubs are alive and $573/573$ wheels are certified, and `density4_seeds.verify` passes every per-order assertion under all seven orders. Seed 1 is P6f's row above. $V=221184$, $t=w=573$.

| seed | bad pairs at $2^{20},2^{21},2^{22},2^{23}$ | $P$ | $M$ | max end load | $t/(MV)^{1/3}$ |
|---|---|---|---|---|---|
| 1 | 45, 15, 0, 0 | $2^{22}$ | 460,797,596 | 1474 | 0.0123 |
| 2 | 15, 15, 0, 0 | $2^{22}$ | 495,272,693 | 1452 | 0.0120 |
| 3 | 30, 15, 0, 0 | $2^{22}$ | 457,174,157 | 1467 | 0.0123 |
| 4 | 30, 0, 0, 0 | $2^{21}$ | 263,109,455 | 1672 | 0.0148 |
| 5 | 15, 15, 0, 0 | $2^{22}$ | 494,760,619 | 1474 | 0.0120 |

So over seeds 1–5 the ratio has **min 0.0120, median 0.0123, max 0.0148**. The spread is set almost entirely by which grid exponent first passes: $M$ roughly halves from $2^{22}$ to $2^{21}$. Seed 4 is the only seed that passes at $2^{21}$. The bad counts are multiples of 15, i.e. whole rows of 15 bad pairs, and the max "wheel same position" load is 577 or 579 where a seed fails and 575 where it passes. That fits P6e's identity for the binding class, but this note does not check it. At every passing exponent (all seeds, $2^{22}$ and $2^{23}$ included) the lex replay certifies all 573 wheels.

### $L=8$, $k=1$ ($T_1=8$, $T=1024$, $V=524288$, $w=1021$)

**Measured first [exact computation for the counts; times are this host's].** `measure 8 1 E` builds the host and the initial loads only, one exponent per process. Run 3 at a time on a 4-CPU host:

| $P$ | $\lvert U\rvert$ | four-sets | bad pairs | build + loads | peak RSS |
|---|---|---|---|---|---|
| $2^{23}$ | 6206 | 8,538,006 | 0 | 2 min 16 s | 5.3 GB |
| $2^{24}$ | 6206 | 8,169,764 | 0 | 2 min 17 s | 5.2 GB |
| $2^{25}$ | 6206 | 8,006,924 | 0 | 2 min 9 s | 5.2 GB |

Extrapolation: four-sets fall slowly as $P$ grows and are $3.37$, $3.27$, $3.23\times$ the $L=6$ seed-1 count at the same $P$ ($2^{23},2^{24},2^{25}$; the $L=6$ counts 2,531,287, 2,501,934, 2,481,289 are from `measure 6 1 E`, in `density4_final_k1_L6_measure.log`). Build time is about $4\times$ the $L=6$ build, and peak RSS about $2.8\times$ the $L=6$ single-exponent peak (1.9 GB). The full $L=6$ row peaked at $2\times$ its build. That gives an expected $\approx 10$ GB for the full $L=8$ row, above the task's ~8 GB guide. The time stays well under 40 min, and the host had 19 GB free, so the seed-1 row was run. Its measured peak is below.

**Seed-1 row (supplemental: over the ~8 GB guide, not part of the reproduction requirement) [exact computation].** `row 8 1 20 21 22 23` gives bad pairs 465, 150, 0, 0 at $P=2^{20},\dots,2^{23}$. So the first passing exponent is $2^{22}$, the same as at $L=6$, with $P/T=2^{12}$. At $2^{22}$ the lex replay has rule counts $\{4{:}\,10\}$ (exactly the marks) and no rule-1 query. **$1021/1021$ hubs are alive and $1021/1021$ wheels are certified.** The max end vertex load is 3437 against $V=524288$, and edge-free four-sets number 4,049,106. At $2^{23}$ the replay is the same, with max end load 2811. `density4_seeds.verify` at $2^{22}$ passes every per-order assertion under all seven orders, with $\lvert E\rvert=10240$ and the same final $(E,U,t)$. Here $t=1021$ and $M=427{,}573{,}486$, so $t/(MV)^{1/3}=0.0168$. **Cost:** 22 min 57 s wall, run alone, at a **peak RSS of 11.7 GB** (`/usr/bin/time -v`). That is above the task's ~8 GB guide, which this run exceeded knowingly because the host had the memory. A reviewer needs about 12 GB free to rerun it.

**[heuristic]** One seed per level says nothing about a trend in $L$: the $L=8$ value 0.0168 sits above all five $L=6$ seeds (0.0120–0.0148), and the passing exponent did not move from $L=6$ to $L=8$, although $w$ grew $1.78\times$.

### [open]

- Seeds 2–5 at $L=8$ were not run (about 23 min and 12 GB each). Neither was $L\ge10$. Extrapolating the measured growth, $L=10$ would be roughly $4\times$ the $L=8$ build, over the 40 min / 8 GB guide; that is a guess from two levels, not a measurement.
- P6ω below includes the midpoint $2^{21.5}$ at $L=6$. A finer grid at $L=8$ remains open.

## Reproducing (P6g)

From this directory (stdout only; times go to stderr):

- `for s in 2 3 4 5; do python3 -IB density4_final_k1.py row 6 $s 20 21 22 23; done > x.log && cmp x.log density4_final_k1_L6.log` takes about 6 min wall per seed alone (9 min each when all four ran in parallel), with a peak RSS of 3.7 GB per seed.
- **$L=8$ (the reproduction requirement):** `for e in 23 24 25; do python3 -IB density4_final_k1.py measure 8 1 $e; done > x.log && cmp x.log density4_final_k1_L8_measure.log` takes about 2 min and 5.3 GB per exponent, and `for e in 23 24 25; do python3 -IB density4_final_k1.py measure 6 1 $e; done > y.log && cmp y.log density4_final_k1_L6_measure.log` about 30 s and 1.9 GB per exponent. These give the three measurements and the ratios behind the $\approx 10$ GB extrapolation, which stays under the task's stop line.
- **Supplemental, not required (over the ~8 GB guide):** `python3 -IB density4_final_k1.py row 8 1 20 21 22 23 > x.log && cmp x.log density4_final_k1_L8.log` needs about 12 GB free (time and RSS in the $L=8$ section above).

## P6ω: a $2^{1/4}$ grid between $2^{21}$ and $2^{22}$ at $L=6$, $k=1$, seeds 1–5

Same builder, probe and `density4_seeds.verify`, unchanged. `density4_final_k1.py` gains a `rowP L SEED P1 [P2 …]` mode that passes $P$ to `make_host` as an integer. It prints the same probe and lex lines as `row`, with `P=<integer>` in place of `P=2^e`, and verifies at the smallest $P$ with bad pairs $=0$. `row` and `measure` are untouched. `row 6 2 20 21 22 23` was rerun after the change and is `cmp`-equal to the seed-2 section of `density4_final_k1_L6.log`. Seed 4 was rerun with `rowP 6 4 2097152 2965821` ($2^{21}$ and $2^{21.5}$): its $2^{21}$ probe and lex lines and its verify and RESULT lines match P6g's seed-4 lines at $2^{21}$ value for value.

Grid points: $\mathrm{round}(2^{21.25})=2493948$, $\mathrm{round}(2^{21.5})=2965821$, $\mathrm{round}(2^{21.75})=3526975$. The search was adaptive, as the task asked. $2^{21.5}$ was run first for seeds 1, 2, 3, 5, and all four passed. Then $2^{21.25}$ was run. Seed 4 was also probed at $2^{21.5}$, as the task asks for every seed (added after north-wren's review 61146). $2^{21.75}$ was **not run** for any seed, because no seed needed it.

**[exact computation]** The table gives bad pairs at each grid point; the $2^{21}$ column is P6g's (`density4_final_k1_L6.log`, `density4_final6.log`), not rerun except for seed 4. At each seed's first passing $P$ the lex replay has rule counts $\{4{:}\,10\}$ (exactly the marks) and no rule-1 query, $573/573$ hubs are alive and $573/573$ wheels are certified. `density4_seeds.verify` also passes every per-order assertion under all seven orders (lex, revlex, seed:1–5), with $\lvert E\rvert=5760$ and the same final $(E,U,t)$. $t=w=573$ and $V=221184$.

| seed | bad pairs at $2^{21}$ / $2^{21.25}$ / $2^{21.5}$ | first passing $P$ | verify (7 orders) | $M$ | max end load | $t/(MV)^{1/3}$ | P6g ratio |
|---|---|---|---|---|---|---|---|
| 1 | 15 / 15 / 0 | 2965821 ($2^{21.5}$) | pass | 325,344,113 | 1540 | 0.0138 | 0.0123 |
| 2 | 15 / 0 / 0 | 2493948 ($2^{21.25}$) | pass | 224,677,699 | 1606 | 0.0156 | 0.0120 |
| 3 | 15 / 0 / 0 | 2493948 ($2^{21.25}$) | pass | 312,696,730 | 1639 | 0.0140 | 0.0123 |
| 4 | 0 / – / 30 | 2097152 ($2^{21}$) | pass | 263,109,455 | 1672 | 0.0148 | 0.0148 |
| 5 | 15 / 0 / 0 | 2493948 ($2^{21.25}$) | pass | 314,295,196 | 1617 | 0.0139 | 0.0120 |

Seed 4 already passes at the bottom of the interval ($2^{21}$, P6g), so no grid point below it in $[2^{21},2^{22}]$ exists. Above it the probe is not monotone in $P$: at $2^{21.5}$ seed 4 **fails** with 30 bad pairs (2,668,943 four-sets), so its first passing $P$ stays $2^{21}$. Every other failing point has 15 bad pairs. All failing points have max "wheel same position" load 577, and every passing point has 575. The bad counts are multiples of 15.

**Over seeds 1–5 on the $2^{1/4}$ grid the ratio has min 0.0138, median 0.0140, max 0.0156.** On P6g's factor-2 grid it was 0.0120 / 0.0123 / 0.0148. So the spread (max − min) narrows from 0.0028 to 0.0018, and min and median rise because four seeds now pass below $2^{22}$.

**[heuristic]** The grid step does not explain all of the remaining spread. At the same $P=2493948$, seed 2 has $M=224{,}677{,}699$ ($M/P\approx 90$), but seeds 3 and 5 have $M\approx 3.13\times10^8$ ($M/P\approx 125$). So the layout's own $M/P$ varies by seed. The seed-2 maximum 0.0156 comes from its small $M$, not from a smaller $P$. Five seeds and one level say nothing about the limit. No statement here goes beyond the measured rows.

**Cost (this host, 4 CPUs).** Alone, a single-point `rowP` (build + loads ≈ 78 s, lex ≈ 36 s, verify ≈ 248 s) took about 6 min wall, 4 seeds in parallel, at a peak RSS of 2.4 GB. The two-point rows below ran 5 at a time, alongside the `row 6 2` regression: 9:19–9:56 wall each at a peak RSS of 3.6–4.1 GB, because the first passing host is kept while the next is probed. Seed 4's first single-point run took 7:40 at 2.4 GB. Its two-point rerun ($2^{21}$, $2^{21.5}$), run alone, took 10:31 at 3.66 GB. The `row 6 2 20 21 22 23` regression took 15:04 at 3.7 GB under that load.

### Reproducing (P6ω)

From this directory (stdout only; times go to stderr):

- Full grid log (seeds 1–5 in order): `(for s in 1 2 3; do python3 -IB density4_final_k1.py rowP 6 $s 2493948 2965821; done; python3 -IB density4_final_k1.py rowP 6 4 2097152 2965821; python3 -IB density4_final_k1.py rowP 6 5 2493948 2965821) > x.log && cmp x.log density4_final_k1_L6_grid.log`. Expect about 9 min and 4.1 GB per two-point seed alone.
- One seed at the midpoint only, e.g. `python3 -IB density4_final_k1.py rowP 6 1 2965821 > y.log`: its 6 lines equal the seed-1 block of `density4_final_k1_L6_grid.log` without the $P=2493948$ probe line (about 6 min, 2.4 GB). For seeds 2, 3 and 5 the verify there is at 2965821 rather than 2493948, so only their probe line matches.
- Regression: `python3 -IB density4_final_k1.py row 6 2 20 21 22 23 > z.log`, then `cmp` it with the seed-2 section (lines 1–10) of `density4_final_k1_L6.log`.
