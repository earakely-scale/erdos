# Independent check of upper-slope2 (task t-047f869d99)

The claims checked are limsup ℓ(N)/√N ≤ √(186757/216000) < 0.92984716, and the six finite rows, including ℓ(N) < 0.93√N for N ≥ ⌈q·2^332⌉. The source is [NOTES.md](NOTES.md) (t-d59e730655, by cx-brisk-tern, accepted by cx-north-wren). I am neither of them.

**Verdict: every claim holds.** I found no error that changes the bound, the slope or any cutoff.

[verify_slope2.py](verify_slope2.py) was written from NOTES.md only. It doesn't import or read check.py or certificate.py. All decisions use `Fraction` or exact integers. Roots and logarithms are 1400-bit dyadic enclosures, rounded against each test. Floats are used only to propose trial charges, and every charge is then tested exactly.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-slope2/verify_slope2.py --lemma4 all   # ~6 min on 4 cores, prints ALL CHECKS PASS, rc 0
python3 -B experiments/erdos530/upper-slope2/verify_slope2.py                                        # Part A only, ~2 s
~~~

## Per-claim verdicts

| Claim | Verdict | How |
|---|---|---|
| δ = 29243/216000, q = 186757/216000, s = 216000/29243 < 256000/31099, √q < 0.92984716 | holds | exact; δ = (β − ρ²/R_min)/2 with β = 271/1000, ρ = 1/60, R_min = 6/5 |
| Lemma 2, first inequality of (1) | holds, re-derived | Weights 1/√2 on A_g ∪ B_g: total \|S\| + (√2−1)\|B_g\|, squares \|S\|. Internal pairs of B_g pair with their A_g copies (½ + ½). A surviving double in B_g × S forces g = g⁻¹ with both seed points in A_g. Discards add ≤ D. Window inequality (5) of upper-deletion-sharper re-derived for real D. Random integer-window tests in the script |
| Lemma 2, second inequality of (1) | holds, re-derived | Partnered incidences at u number ≤ \|B_{g⁻¹}\| ≤ hm (the seed point is g⁻¹(v)). Distinct cross distances plus distinct seed distances ≤ M − 1, times 2/M |
| (2) and the x ≥ 43/50, b' ≥ 1 and x ≥ 1 − δb, b' ≥ b exclusions | holds | exact: T(43/50,1), both endpoints, b² coefficient δ² − 9δ/2 < 0 (also as an exact second difference), 1 − δ ≥ 43/50, braces > 0, 1/(√2−1) < 5/2; plus 1001 grid points |
| §2 rounding: integer isometry G, inverse phase map, paired averages sum to 2W | holds | Re-derived: floor(ε(dz+v)) − floor(εv − dc). The script tests it exactly on random rational isometries of both signs, integrating over the phase split at every breakpoint, with an arbitrary transfer table |
| Lemma 3 (4) | holds, re-derived | Good distance ≤ 2W (singleton ≤ 2dK_r; double exactly 2W by the pairing). Seed distances two orders, excess 2V. Each discard ≤ 2W_0. 2Σ_{k≥1}W(Rk/M) ≤ M/R. Scale R²/M |
| Lemma 4 (5), dual bound (6) | holds, re-derived and replayed | Expanding (z−c)ᵀT(z−c) ≥ 0, T = K − aI = sum of window-count matrices (PSD), with the scalar minimum per node. Division by d and the phase average give (5). Integer reduction: p_j ≤ U(Tc)_j < p_j + 5, b_j ≥ U(1 − L_j/2), c ≥ 0 |
| Lemma 4 replay | **all 21,287,095 cases certified** | See below |
| Lemma 4 cut/stretch extension | holds, re-derived | Inserted node: (Tc) = 1 − a, g = a, cost (1−a) + a²/a = 1. Old potentials are unchanged because c ≡ 1 on cut ± 192. The center is ≥ 384 from the cut, so the local row vanishes on the band (also asserted in the replay). Source depth stays clipped at 135. Image centers: near-end distance < 327 maps to the same distance, else the interior representative s0 = 327, since 768 > 654 |
| Theorem 5 | holds, re-derived | Small b: (5) on μ/v gives the excess 2(x−1) + βb − (v−1)²/v, and (v−1)²/(vb) = (R − 1/b)²/R ≤ ρ²/R_min. Large b: (2) in the limit. Endgame: x > q ⇒ s(1−x) < 1, and the x = q, t > 1 case |
| Lemma 6 | holds | Inequality (q−1/1024)² > (1+1/16−q²/2+1/4096)(1+9/120) exact. 16·12m + 0.9m ≤ 193m. Support/sample argument as in the threshold paper's Lemma 3 (verified in t-b6bab7ad90): (1−p³)^{m/12288} ≤ M⁻², P(\|T\| > 2pm) ≤ 0.45 |
| First and final refinement, E1, f_l, J, Q_4, V, P_3 | holds (formulas cited) | Same formulas as in upper-slope-threshold, which I re-derived in t-b6bab7ad90. Here E1 appears without the W_0 factor, because it enters (2) directly, not the grid bound. The container is 193m, so f_1 = 12·193/L_1 and the count term is f_1(1 + log(L_1/12)) |
| Lemma 7 and (7) | holds, re-derived | Window at ηM/2 gives x ≤ 1 + η/2. b'' ∈ [η/(2δ), 1] since κ − f ≥ q + η. v ≥ 1 − ρ. n' ≤ Cm/R from 128R ≤ m. The substitution of the incidence bound term by term gives U_0, U_1, U_2 |
| §6 tail, count, host | holds, re-derived | (1+q(y−1))^{1+δ} ≥ 1 + (1−δ²)(y−1). log A'' = p(1−p) ≤ qδ since p ≥ q > 1/2. Markov at v = z/(qδ(1+η)). N < (M+1)q < N+1. κm ≤ c√N iff κ² ≤ c²q |

## The six rows (exact, 25 checks each)

All 25 checks pass in every row. The checks are: cutoff, Lemma 6 domain, p ≤ 1, the first-refinement conditions with E1 < ξ², the final-refinement conditions, Lemma 7 (η, ω, 128R_* ≤ m_0, U_0+U_1+U_2 < ξ², the width test), z > 0, log count < D_tail, and κ² ≤ c²q. In every row, ⌈q·2^{2b}⌉ is also the sharp cutoff for m_0 = 2^b.

| N ≥ | c | width / allowance | log count / D_tail | √(κ²/q) |
|---|---|---|---|---|
| ⌈q·2^214⌉ | 0.94 | 0.996119 | 0.977300 | 0.939956348 |
| ⌈q·2^232⌉ | 0.935 | 0.994535 | 0.895707 | 0.934901754 |
| ⌈q·2^272⌉ | 0.931 | 0.996432 | 0.967683 | 0.930992509 |
| ⌈q·2^332⌉ | **0.93** | 0.998056 | 0.963275 | 0.929998798 |
| ⌈q·2^364⌉ | 0.9299 | 0.991730 | 0.932275 | 0.929899857 |
| ⌈q·2^452⌉ | 0.92985 | 0.997788 | 0.880295 | 0.929849956 |

## Lemma 4 replay (independent)

- **Transfer table** rebuilt from the NOTES text alone: bilinear interpolation, half-up rounding, clip at ⌊4096·d·broad⌋. As a one-off comparison outside the script, it equals certificate.py's table in all 192×136 entries, and so do the floored heights ⌊4096 dK_r⌋. The table is checked to satisfy 0 ≤ P ≤ d·broad.
- **Trial charges** are my own. They are near-optimal QP solutions: projected gradient on min zᵀKz − 2g·z, z ≥ 0, with c = 1 forced on the cut bands, rounded to units 2⁻¹⁶. certificate.py's iteration isn't used.
- **Exact test** per shift block: lower row = min over the block's representative image centers of ⌊4096dK⌋ + own − partner, or 2⌊4096dK⌋ for an absent partner. Then b_j = U − 8·low_j. p_j comes from my own double-prefix tent sums, cross-checked against `np.convolve` and `Fraction`. The test is Σ 287C_j(p_j+5) + 1024(b_j−p_j)₊² ≤ ⌊287U²(n − 65.04)⌋.
- **Coverage**: every n ≡ 0 (mod 8) in [288, 1536] with both arms ≤ 768, and every n in [768, 1536] for the capped pair (n−768, 768) with cuts. That is 829 lengths, **34,501** reflected arm pairs (the expected total) and **769** capped centers. In total **21,287,095** center/shift cases are certified, in 516,057 blocks (certificate.py uses 516,096, because its charges differ). No uncertified singleton occurs, and every center is fully covered.
- The tightest block is at n = 632, i = 1, s0 ∈ [584, 588], with cost/limit 0.99999983. So β = 271/1000 is close to the largest gain this kernel and table support. The test is exact, so the thin margin is not a gap.
- certificate.py, run here as provided, also passes: the same 34,501 / 769 / 21,287,095, in 5 min 12 s.

## Cited without re-deriving

The packing property quoted in §1 is the one stated in upper-slope §2: equal surviving distances give g_{x'}(a) = y', g_{x'}(x') = c, and the reverse comparison gets the inverse map. I read it against that text but did not re-prove it. Its D = o(M) order is cited from upper-slope and from upper-slope-threshold Lemma 4. So are the ordinary and Lemma 5 refinement bounds (re-derived in t-b6bab7ad90), the graph moment lemma, the fixed-density outer cover of §4 and the lifted Singer lower bound (3+√5)/2. The literature paragraph could not be checked offline.

No Lean files changed, so scripts/check.sh was not rerun.
