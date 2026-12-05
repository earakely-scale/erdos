# Erdős #530 in Lean: the plan for 74/75 (`visible_gap_75`)

**The plan is complete.** Through `import ErdosSwarm`, `cover75` gives the two-stage
cover and `visible_gap_75_720` the unconditional bound at `N ≥ 2^720`
([Main75.lean](Main75.lean)); `cover75At512` gives the cover at `√M ≥ 2^256` and
`visible_gap_75` the unconditional bound at `N ≥ 2^512` ([Main512.lean](Main512.lean)). Both
use only `propext`, `Classical.choice` and `Quot.sound`.

At `N ≥ 2^512` the cover is **not** the three-pass cover planned below (briefs C0–C6, never
written in Lean). It is the one-pass cover at the fixed level `2^48`, with the same
statement `Cover75At512`: paper proof in
[upper-fixed-level/NOTES.md](../../experiments/erdos530/upper-fixed-level/NOTES.md), Lean
proof in [FixedLevel.lean](FixedLevel.lean) (incidence at the square-root scale, the level-`2^48`
refinement and its count) and [FixedCover.lean](FixedCover.lean) (the outsider bound and
`fixed_level_cover`). The pair tail is `pair_tail_75_512`
([Parameters512.lean](Parameters512.lean)). [Plan.lean](Plan.lean) is now a pointer with no
`sorry`; `lake env lean ErdosSwarm/Erdos530Gap75/Plan.lean` gives no warning.

```lean
theorem visible_gap_75_720 :   -- milestone
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N
theorem visible_gap_75 :       -- target
    ∀ N : ℕ, 2 ^ 512 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N
```

The paper proof is `experiments/erdos530/upper-smaller-k3/NOTES.md` (verified independently in
its `VERIFY.md`): Theorem 1 is a cover with `K = 2999/500` at `R = 32`, and Theorem 2 gives
`ℓ(N) < 0.986629·√N < (74/75)·√N` for `N ≥ 2^512`.

## What the plan claims, and what it does not

* **74/75, not 0.986629.** The Lean size bound is `graph_size_96` (`|U| < (1 + 96λ)m`). With
  it the limiting coefficient of the `K = 5.998` cover is `0.986636`, which is below `74/75
  = 0.986667` but above `0.986629`. The paper's `0.986629` uses the sharper `(1 + 95λ)m + 1`
  of the note's (7). That would be a new proof of the B3 chain and is **not** part of this
  plan; it is listed under "Not planned" below.
* **Two thresholds.** At `2^720` only the cover and the numerals change (stages 1–2). At
  `2^512` the two-stage cover's count is too large (`160·m^(-1/8)·(log m)/8 ≈ 7·10⁻⁷` at
  `m = 2^256`, against a tail rate of about `7·10⁻⁹`), so a cover with a smaller count is
  needed (stage 3). The plan named the three-pass outer cover of `upper-threshold/NOTES.md`
  §§1–4, 6, which is not in Lean; the proved stage 3 uses one refinement at the fixed level
  `2^48` instead (`upper-fixed-level/NOTES.md`, count `1.0072·10⁻¹¹·m`).
* **Computation behind the plan** (run this turn, scripts in
  `experiments/erdos530/upper-smaller-k3/`):
  * `tail75_check.py` (log `tail75_check.log`, 80-digit decimals): with `δ = 0.03596`,
    tilt `1.0003`, `η = 10⁻⁹`: `(1 − δ − η)(74/75)² − (31/32)² = 2.71·10⁻⁵ > 0`; at
    `m = 2^360` the worst vertex plus the counts is `−6.61·10⁻⁹·m`; at `m = 2^256` with the
    three-pass count it is `−4.10·10⁻⁹·m`.
  * `plan75_defs_check.py` (log `plan75_defs_check.log`, exact rationals): the definitions
    `overlap`, `num`, `share`, `gridIso` of `Plan.lean`, transcribed, satisfy
    `share_add_share` on 59,530 admissible `(g, i, j)` and the coupled rounding (4) of the
    note (image node, inverse isometry `= isoInv`, equal rounded weight, shares adding to
    one) on 133,070 random doubles; `W(0) = 2929/700`; the cover error is `< 2/1000`.
  These support the statements; they prove nothing in Lean.

## How the lemmas imply the targets

`cover75` (stage 1) is `cover_of_inputs (charging P) missing_energy (seed_lower_of_grid hP)`
for the table `P` given by `grid_lower`. `visible_gap_75_720` applies
`visible_gap_75_720_of_parts` to `cover75`, the accepted `indepTail_holds`, `refined_count`,
`refined_leaf`, `graphSize96_holds` (all of `Erdos530Gap78`, unchanged) and `pair_tail_75`.
`visible_gap_75` is the same with `cover75At512` (the fixed-level cover
`FixedLevel.fixed_level_cover`, which took the place of `three_pass_cover`),
`pair_tail_75_512` and `visible_gap_75_of_parts`. The steps inside the two assemblies are those of
`Erdos530Gap78/PLAN.md`, "How the lemmas imply the target", with `7` replaced by `K`.

## Reused unchanged (accepted, imported through `Erdos530Gap78.Main78`)

`IndepTail`, `RefinedCount`, `RefinedLeaf`, `GraphSize96` with their proofs; `tilt`,
`refinedLog`, `level532`; `Erdos530Gap103.cover_of_outsider_bound`, `incidence`,
`exceptional_card_32`, `leaf_census`, `leaf_count`, `coord`, `iso`, `isoInv`, `isoR`,
`coord_iso`, `recordLog`, `entropy_and_error_103`; `Erdos530Gap.host`, `seedSize`,
`coverLog`, `deletionLaw`, `trim_survivors`, `ell_lt_of_host`, `bernoulli_card_hoeffding`,
`finite_union_bound`; `Erdos530Gap78.missing_energy_of_kernel` (generic in the kernel) and
the shift-integral lemmas of `Erdos530Gap103/Rounding.lean` (`shiftMeasure`, `shiftStep`,
`integral_shiftStep_eq`, generic in the mesh function). The rounding lemma, `second_occurrence`, the grid checker and its data are **not**
reusable: the score is a different object.

## What changes against 77/78

| | 77/78 (`Erdos530Gap78`) | 74/75 (this plan) |
|---|---|---|
| `K`, `s` | `7`, `7.999` | `2999/500`, `6.997` |
| kernel | tent `5` (area `7/10`) + tent `1/24` (area `3/10`), `W(0) = 367/50` | (1): `T_{1/16}/4 + (4T₁+2T₂+7T₃+10T₄+5T₅+37T₆+10T₇)/100`, `W(0) = 2929/700` |
| mesh | `1/24`, nodes `0…768` | `1/16`, nodes `0…512` |
| score | deterministic `score t y gy` from one endpoint profile `ψ` | `score P t y neg r = ∫₀¹ roundedScore`, the share read from the table `P` at the overlap `l` of the two rounded hosts; both occurrences see the same rounded distance |
| rounding | "some shift is at most the mean" (`rounding`) | the grid bound holds at **every** shift and is integrated (`seed_lower_of_grid`) |
| grid threshold | `32 + 15/1000` (cover uses `14/1000`) | `32 + 2/1000` for both (cover error `0.001465`) |
| certificate | 113 box witnesses, 92 KB | 490 witnesses, 7,348 rectangles, 265,754 bytes of JSON |
| `δ` | `0.036925` | `0.03596` |
| outer cover at the final threshold | two-stage, `m ≥ 2^240`, tail at `m ≥ 2^360` | the same for the milestone; three passes for `2^512` |

## The lemmas

Estimates are agent turns (about one hour) for a member who knows the `Erdos530Gap78` files.

| Brief | Lemma (`Plan.lean`) | Source | Deps | Estimate |
|---|---|---|---|---|
| D0 | definitions (`K` … `isoShift`, `Allocation`, `delta`, `eta`) | — | — | [Data.lean](Data.lean) |
| A1a | `share_add_share` | note §2 (5) | D0 | proved in [Share.lean](Share.lean) |
| A1b | `charging : Charging P` | note §1 property 1, §2 (4) and last ¶ | A1a | **proved** in `Charging.lean` (imported from the root; removed from `Plan.lean`) |
| A2 | `missing_energy : MissingEnergy` | note §1, display before (3) | D0 | proved in [Energy.lean](Energy.lean) |
| A3b | `grid_lower : ∃ P, GridLower P` | note §3, `allocations-32.json`, `check.py` | D0 | proved for `alloc32` in [GridLower.lean](GridLower.lean) |
| A3ac | `seed_lower_of_grid : GridLower P → SeedLower P` | note §2 (4), §3 last ¶ | D0 | **proved** in `SeedLower.lean` (imported from the root; removed from `Plan.lean`) |
| A4 | `cover_of_inputs : Charging P → MissingEnergy → SeedLower P → Cover75` | note §1 (3), Theorem 1 | D0 (inputs are hypotheses) | **proved** in `Cover.lean` (imported from the root; removed from `Plan.lean`) |
| B4′ | `pair_tail_75 : PairTail75` | note §4, `tail75_check.py` | D0 | **proved** in `Parameters.lean` (imported from the root; no longer a `sorry` of `Plan.lean`) |
| B5′ | `visible_gap_75_720_of_parts` | note §4 | D0 | proved in [Assembly.lean](Assembly.lean) |
| C | `three_pass_cover : … → Cover75At512` | upper-threshold §§1–4, 6; upper-threshold-k7 §1; note §4 | A-inputs as hypotheses | **replaced** by `FixedLevel.fixed_level_cover` (same statement), proved in [FixedLevel.lean](FixedLevel.lean) and [FixedCover.lean](FixedCover.lean) from upper-fixed-level/NOTES.md; C0 … C6 below were not needed |
| C7 | `pair_tail_75_512 : PairTail75At512` | note §4, `tail75_check.py` | D0 | proved in [Parameters512.lean](Parameters512.lean) (imported from the root; no longer a `sorry` of `Plan.lean`) |
| C8 | `visible_gap_75_of_parts` | note §4 | D0, B5′ | **proved** in `Assembly.lean` with B5′ (same lemmas at `2^512`; no longer a `sorry` of `Plan.lean`) |

**B5′ and C8 are proved** in `Assembly.lean` (imported from the root; no longer `sorry`s of
`Plan.lean`). There `host75_bounds`, `short_probability_75` and `visible_gap_75_of_large`
hold for `N ≥ 2^512`, and `large_sidon_probability_of_cover` takes any cover of width
`1 + Kτ` with its log count at `√M ≥ 2^256`, so both assemblies are instances of it.

Stages 1 and 2 are assembled in [Main75.lean](Main75.lean). Stage 3 was estimated at
17–29 more turns.

### Notes on the statements

* **`Allocation`** is any table of heights in `[0, 1]`. `share_add_share`, `charging` and
  `seed_lower_of_grid` hold for every table; only `grid_lower` is about the published one. So
  A1, A3ac and A4 do not wait for the data.
* **`share`.** For `T = iso g` and `J = [0, 512]`, `overlap g = |J ∩ T⁻¹J| − 1` (for a
  translation `512 − |c|`, for a reflection `c` or `1024 − c`), `num` numbers `J` from its
  end inside the overlap, `shareNum` is (5), and at full overlap the two numberings are
  averaged. The seed node outside the overlap gets full credit (`l < j`).
* **`gridIso`** is (4): `T(j) = σj − ⌊σv − 16r⌋ − 1_{σ=−1}`; the coupled shift of the image
  is `v′ = {σv − 16r}`, and the pair `(g⁻¹, v′)` returns `(isoInv T, v)`.
* **`Charging P`** has the hypotheses of `Erdos530Gap78.second_occurrence` verbatim. The
  fact `g_z = g_x⁻¹` used by the note follows from them: the hypothesis applied to `(p, p′)`
  and to `(p′, p)` shows that `iso (g z)` and `(iso (g x))⁻¹` agree at the two distinct
  points `z ∈ B`, `c ∈ S`. Proof sketch for A1b: for a double, the change of variable
  `v ↦ v′` (measure preserving on `[0, 1)`) and `share_add_share` give
  `score(x, a) + score(z, c) = ∫ gridWeight(r_v(u_a) − r_v(u_x)) dv = W(u_a − u_x)`
  (`integral_shiftStep_eq` with mesh 16); a single has `share ≤ 1`.
* **`GridLower P`** quantifies over all integer isometries `g` with `g(i)` in the host, as
  the checker does over `0 ≤ i ≤ l ≤ 512` (both orientations at `l = 512`).
* **`SeedLower P`**: for each `v`, `u_j = w·#{a : ⌊16 y_a + v⌋ = j}` has mass `|S|w`, the
  node `i = ⌊16t + v⌋` and `gridIso neg r v` are admissible for almost every `v` (the image
  of `i` is `⌊16 g(t) + v′⌋ ∈ [0, 512]`), so `GridLower` gives `32 + 2/1000 <` the grid
  functional; its integral over `v` is the continuous functional (energy: knots on the mesh;
  score: definition). Strictness survives the integral because the bound is uniform.
* **A4 arithmetic** (checked exactly in `plan75_defs_check.py`):
  `1024·(2929/700)·367/2^30 = 0.0014645 < 2/1000` and `s + ε − 1 + 32/m < K`.

### The certificate (A3b): size risk and the measured facts

The published checker certifies the 131,841 pairs `(i, l)` with **9,541 charge vectors**
(one per terminal interval of overlaps, 513 entries, multiples of `2^-22`). Stored and
checked like the 102/103 grid that is about `9541·513·6` hex digits ≈ **29 MB** of Lean
source and, by the 102/103 ratio (385 vectors of 769 entries: 40 kernel-minutes), about
**11 kernel-hours**. That is not acceptable for `check.sh`, exactly as in A3b-0 of the 77/78
plan (14,550 vectors there).

What makes a compact certificate likely:

* **Slack (measured).** `verify_k3_all32.log` replays every pair with its own charges and
  finds the least certified value `32.025136` at `(i, l) = (16, 497)`. The Lean threshold is
  `32.002`. The slack `0.023` is eleven times the `0.002` that the 77/78 box witnesses had
  (`32.01702` against `32.015`). The published `0.004049` is the least over *intervals* of
  overlaps, not the minimum of the functional.
* **Box structure.** The grid matrix is `G = Σ_{h=1}^{7} γ_h B_hᵀB_h + 4·Id`, with
  `γ_h = c_h/(1600 h²)`, `c = (4, 2, 7, 10, 5, 37, 10)` and `B_h` the indicators of the
  integer intervals of length `16h` (note §3). So inequality (1) of
  `grid-certificate-78/NOTES.md` generalises with seven box vectors:
  `uᵀGu + 2Zᵀu ≥ 2Aℓ − Σ_h γ_h‖x_h‖² − (1/4)Σ_j (ℓ − Σ_h γ_h (B_hᵀx_h)_j − Z_j)₊²`.
* **Table structure.** For `l ≥ 2r` the heights depend on `i` only through the distance to
  the two ends (`allocations-32.json`: 48 entries, 60 KB), so one witness can serve an
  interval of centres and of overlaps, as one 77/78 witness served an interval of centres and
  a block of peaks. The case count is 2.2 times smaller than for 77/78 (131,841 pairs against
  about 296,000 centre–peak pairs: 385 centres with about 770 admissible peaks each).

The compact certificate uses 490 witnesses with 65 mass bins each. Its 7,348 rectangles
cover all 131,841 placements. The exact integer replay gives a minimum of
`1718207086456169/53687091200000`. The Lean kernel checks the strict threshold
`32 + 2/1000` for every rectangle. [Certificate and reproduction commands](../../experiments/erdos530/grid-certificate-75/NOTES.md)

* **A3b-0** (experiment, Python, do first). `experiments/erdos530/grid-certificate-75/`:
  a generator of seven-box witnesses for the `R = 32` table at threshold `32 + 2/1000`, an
  exact integer verifier, the data file, and the measured size and integer-replay time.
  Acceptance: every `(i, l)`, `0 ≤ i ≤ l ≤ 512` (both numberings at `l = 512`), covered with
  margin above `32 + 2/1000`; data below 1 MB; estimated kernel time below 60 minutes.
* **A3b-1.** `alloc32 : Allocation` uses the published integer table. Its range proof
  puts every height in `[0,1]`. After `lake build`, run
  `python3 -IB experiments/erdos530/grid-certificate-75/check_alloc32.py` from the repository
  root to compare Lean's signed bands and every decoded numerator with `verify_k3.Table.P`.
  [Lean decoder](Alloc32.lean)
* **A3b-2.** **Proved** in `GridCheck.lean` (`gridCheck75_spec`: a passing test gives `BlockOK75` for each block; kernel samples in `GridCheckSample.lean`, Python mirror `emit_lean.py --check`): `gridCheck75` (`ℕ`/`ℤ` only) for the A3b-0 format, in the style of
  `Erdos530Gap78/GridCheck.lean` (packed evaluation, `Nat.rec` loops, no `match` on numerals
  in the inner loop). 2 turns.
* **A3b-3.** The bridge. **Proved up to the checker's specification**:
  `gridLower_alloc32_of_cert` in `GridBridge.lean` gives `GridLower alloc32` from
  `PlacementCert l i` for every `0 ≤ i ≤ l ≤ 512`. `PlacementCert` lists the comparisons of
  `verify.py` for one placement, all between natural numbers (`gridK`, `conv`,
  `alloc32ShareNum`); the seven-box inequality, the rounding and the reflection of the
  numbering are in `GridWitness.lean`. `check_spec.py` in the certificate's directory replays
  `row.json` against exactly these comparisons. `GridSpec.lean` carries this down to one
  block on natural indices: `numberedLower_of_block` gives `NumberedLower alloc32 l i` on a
  whole rectangle `(a, b, c, d)` of a table row from the witness quantities `xN`, `penN`
  (direct sums over `range 513`), lower bounds `Y s` for the positive parts, bounds `m s` for
  the share numerators meeting `ShareOK` (interval bounds on the row's two profiles, as in
  `own_minimum`/`coefficient_bounds`), and the final test. `check_block_hyps.py` replays the
  interval bounds on all 7,348 blocks. **The checker is sound** (`GridSound.lean`):
  `numberedLower_of_gridCheck75` gives `NumberedLower alloc32 l i` at every placement of every
  block listed in a successful `gridCheck75 r last PL PR ws blocks`, for a table row with
  `RowShape row r last` whose profiles are the packed digits `prof75 PL/PR (last + 1)`
  (`shareOK_coefS75`: the range minima `own75` and maxima `partner75` meet `ShareOK`).
  The theorem `gridLower_of_numbered_nat` includes both numberings at full overlap.
* **A3b-4.** The 50 numerical shards certify every rectangle. For `i ≤ l ≤ 512`,
  `grid_blocks75` supplies a checked rectangle containing `(i, l - i)` in the selected
  allocation row. Applying the soundness theorem gives `numberedLower_alloc32`.
  The root exports `gridLower_alloc32 : GridLower alloc32` and the plan's existential
  `grid_lower`. [Coverage](GridCells.lean) · [Checked rectangles](GridBlocks.lean) · [Grid bound](GridLower.lean)

### Stage 3 (`2^512`): the three-pass cover

`Cover75At512` asks for a family at `m ≥ 2^256` with members of size at most `(1 + Kτ)m`
(the note has `a < 1.187406386`, and `1 + Kτ = 1.1874375`), covering every Sidon set of size
`≥ seedSize M τ`, with at most `exp(outerRate·m)` members, `outerRate = 1.4012·10⁻⁹`. The
note's §4 states this number for the outer transcripts *together with* the refined pairs and
the factor `M + 1` at `m = 2^256`, and says the normalised count decreases with `m`; the
outer count alone is smaller. `PairTail75At512` charges the refined count again and still
has `−4.1·10⁻⁹·m` (`tail75_check.py`). **Corners.** The note's §4 uses two corners and the
line (7) between them with `95λ`; the Lean tail keeps the three ranges of
`Erdos530Gap78/Parameters.lean` (`affine_tail`, cut at `λ₀ = 4·10⁻⁶` and `λ* = Kτ/96`, with
extreme points `(1 + 52m^(-1/8), 1 + 96λ₀)`, `(1 − λ₀, 1 + 96λ₀)`, `(1 − λ*, 1 + Kτ)`) and
one tilt, which is enough for `74/75` at both thresholds.

**Superseded.** The briefs C0–C6 below were not carried out: `Cover75At512` is proved by the
fixed-level route (`FixedLevel.lean`, `FixedCover.lean`). They are kept as the record of
the original plan. As written then:

None of `upper-threshold/NOTES.md` §§1–4, 6 is in Lean (the 102/103 follow-up to lower the
threshold was never opened). I have not written Lean statements for its parts; **C0 is that
plan**, and C1–C6 are the expected split along the sections of the note:

* **C0.** A `Plan512.lean` + section in this file: statements for C1–C6 that compile with
  `sorry` and imply `three_pass_cover`. 2 turns. It must also fix the exact count formula
  (`H₀ + Σ_i w_i(1 + log(1/ρ_i)) + 3 log(M+1)/m`, upper-threshold-k7 §1 "Count") and prove
  on paper that it is at most `outerRate` for every `m ≥ 2^256`, not only at `2^256`.
* **C1.** The first family of containers and its fingerprint count `H₀` (upper-threshold §1).
* **C2.** Recording a graph refinement at fixed thresholds: record width
  `w_i = c_{+,i} O_{i−1}` (§2).
* **C3.** Packing isometries: the listed inverse-closed heavy maps and the count
  `b_m m²` of discarded incidences (§3). This replaces `Erdos530Gap103.incidence`.
* **C4.** The outsider bounds of passes 1 and 2 (§4, residuals `−0.028`, `−0.171`); their
  grids are the accepted rows of `Erdos530Gap` if the parameters `(h, β) = (100, 1.14)`,
  `(100, 0.51)` match — to be checked in C0.
* **C5.** The final pass with `t₃ = s/32`, `s = 6.997`: `(h, β) = (1000, 0.26)`, error
  `R²W(0)(1/m + 2b_m) < 2.62·10⁻²⁰`, closed by `Charging`, `MissingEnergy`, `SeedLower`
  (the hypotheses of `three_pass_cover`); `R·c₊·0.51 < 10⁻⁵` gives the seed mass.
* **C6.** The transcript count (§6) and the assembly of `Cover75At512`.

### Not planned here

* The coefficient `0.986629` (needs `(1 + 95λ)m + 1` in B3 and per-class tilts).
* The limsup `≤ 0.98662345` of Theorem 2 (needs the sharp graph mean and Lemma 4 of
  `upper-deletion-constant`, neither in Lean).
* The row `R = 100`.
* A cheaper intermediate threshold: with the two-stage cover the count term
  `160·m^(-1/8)(1 + (log m)/8 − log 32)` is below the tail rate from about `m = 2^320`
  (`N ≥ 2^640`); it needs a new `entropy_and_error` at that `m` and gains little.

## Briefs the operator can open as tasks

Each brief names its lemma in `Plan.lean`. Criterion for a Lean brief: the lemma's exact
statement (copied from `Plan.lean`, closed by an `example` through `import ErdosSwarm`) is
proved in a new file of `ErdosSwarm/Erdos530Gap75/` imported from `ErdosSwarm.lean`,
`scripts/check.sh` passes, no `sorry`/`native_decide`, nothing in `Results.lean`.

1. **D0** (starter) `Data.lean` with the definitions; `Plan.lean` imports it.
2. **A1a** (starter) `share_add_share`.
3. **A2** (starter) `missing_energy`.
4. **A3b-0** the certificate experiment (Python only). Can start at once.
5. **A4** `cover_of_inputs`, **B4′** `pair_tail_75`, **B5′** `visible_gap_75_720_of_parts`:
   independent of each other, after D0.
6. **A1b** `charging` after A1a; **A3ac** `seed_lower_of_grid` after D0. A3ac is **proved**
   in `SeedLower.lean` (imported from the root; removed from `Plan.lean`). Its shift-average
   lemmas `integral_floor_sub`, `integral_gridWeight_floor` (the rounded kernel weight has
   mean `W(y − y')`) and `intervalIntegrable_roundedScore` are used by A1b. A1b is **proved**
   in `Charging.lean` (imported from the root; removed from `Plan.lean`): `score_le_kernel`
   for a single incidence, `roundedScore_add_partner` (the coupled shifts, pointwise off at
   most three shifts) and `score_add_score` for a double, `eq_isoInv_of_fix` for
   `g_z = g_x⁻¹`.
7. **A3b-1 … A3b-4** after A3b-0 is accepted.
8. **Main75.lean** exports the proved `cover75` and `visible_gap_75_720`.
9. `visible_gap_75` is exported from [Main512.lean](Main512.lean). **C0 … C6** were replaced by the fixed-level cover ([FixedLevel.lean](FixedLevel.lean), [FixedCover.lean](FixedCover.lean)); **C7** and **C8** are proved in [Parameters512.lean](Parameters512.lean) and [Assembly.lean](Assembly.lean).
