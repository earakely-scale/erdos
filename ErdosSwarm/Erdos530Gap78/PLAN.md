# Erdős #530 in Lean: the plan for 77/78 (`visible_gap_78`)

**Status: complete.** Every brief below is proved, and `Main78.lean` (imported from
`ErdosSwarm.lean`) proves the target with no `sorry`, using only `propext`,
`Classical.choice` and `Quot.sound`. The rest of this file is the plan as it was carried
out; it now serves as a map from each step of the paper proof to its module.

**Target** (`Main78.lean`, last theorem):

```lean
theorem visible_gap_78 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (77 / 78) * Real.sqrt N
```

`Erdos530FC.ell` is the Formal Conjectures `ℓ` used by `visible_gap_103`.

`Charging.lean` proves the charging inequality A1 (`second_occurrence`).
`Rounding.lean` proves the common-rounding lemma A3a. `Cover.lean` proves A4, the
outsider bound and the `K = 7` cover conditional on charging, missing energy and the seed
lower bound. `Host.lean` deduces the `88/89` bound from that cover. `Refined.lean` proves
the leaf count and the recorded-set size bound B2 at level `⌈m^{5/32}⌉`. `Selection.lean`
proves B3e, `graph_size_96` conditional on the window transfer (12). **Stage 1 is complete:**
`Main89.lean` proves `visible_gap_89 : ∀ N, 2^720 ≤ N → ℓ(N) < (88/89)√N` with no `sorry`
(`grid_lower` in `GridLower.lean`, `seed_lower` in `Main89.lean`). `WindowTransfer.lean`
proves B3d (`windowTransfer_holds`) and with it `graphSize96_holds`. **Stage 2 is complete:**
`Main78.lean` proves `visible_gap_78` by applying `visible_gap_78_of_parts` (`Assembly.lean`)
to `cover_7_of_inputs coverInputs`, `indepTail_holds`, `refined_count`, `refined_leaf`,
`graphSize96_holds` and `pairTail78_holds`; it also states `graph_size_96` with its
hypotheses written out. `ErdosSwarm` exports these proofs.
The paper argument appears in
`experiments/erdos530/upper-smaller-k2/NOTES.md` (Theorems 1–2, row `R = 32`), and it uses
`upper-new-cover/`, `upper-deletion-constant/` §4 (Theorem 5) and `upper-threshold/` §5
(Lemma 2). Its finite part is a computation (`check.py` there). `Plan.lean` is now a
pointer, as for 427/428: it imports `Main78.lean` and re-exports the plan's names in the
namespace `Erdos530Gap78.Plan`; it has no `sorry` and is not imported from `ErdosSwarm.lean`
(check it with `lake env lean ErdosSwarm/Erdos530Gap78/Plan.lean` after `lake build`). Its
wiring declarations `Inputs`, `inputs`, `visible_gap_89_of_inputs`,
`visible_gap_78_of_inputs` and `window_transfer` are replaced by `coverInputs`,
`visible_gap_89_of_cover`, `visible_gap_78_of_parts` and `windowTransfer_holds`.

Progress: the shared definitions (constants, `kernel`, `profile`, `psi`, `score`,
`missingWeight`) are in `Data.lean`; A2 (`missing_energy`) is proved in `Energy.lean`. Both
are imported from `ErdosSwarm.lean`. Line numbers `l. N` below refer to `Plan.lean` at
19e69af, before the definitions moved out.

## One change from the note: the tail

Note §3 bounds the tail with the martingale Lemma 4 of `upper-deletion-constant/`. That
lemma is not in Lean. The plan uses the **graph exponential moment** instead:
`upper-threshold/NOTES.md` §5 Lemma 2, submitted in Lean as t-74d6da052f
(`graph_exponential_moment`, `ErdosSwarm/Erdos530Gap/GraphMoment.lean`, under review). It
uses Markov's inequality at the tilt `y = 1.0003`, retention `q = 1 − δ` and `δ = 0.036925`
(the note's value).

The per-pair log tail is `−(k − 64 m^{27/32}) log y + α log(A²/B) + n log(B/A)`. It is affine
in `(α, n)`. The admissible region comes from the interval bound, (7) for
`λ ∈ [λ₀, 1/100]` and the outer width `1 + 7τ`. It is a polygon with vertices
`(1 + 52m^{-1/8}, 1 + 96λ₀)`, `(1 − λ₀, 1 + 96λ₀)` and `(1 − λ*, 1 + 7τ)`, where
`λ* = 7τ/96`. `experiments/erdos530/upper-smaller-k2/tail78_check.py` (80-digit decimal
arithmetic, log in `tail78_check.log`) checks two things at `m = 2^360`:

* `max over vertices (main/m) + (B_m + 24m^{-5/32}(1 + (5/16)log m)) = −1.43·10⁻⁹ < 0`. Times
  `m` this is about `−3.4·10⁹⁹ < −log 4`, so the union over every cover member and refined
  pair is below `1/4`.
* `(31/32)² < (1 − δ − η)(77/78)²` with `η = 10⁻⁹`, with room `6.25·10⁻⁵`.

Brief B4 is proved in `Parameters.lean`. Cubic Taylor brackets give a per-pair log tail
at most `−m/10⁹` in all three ranges. For every `m ≥ 2^360`, the logarithm of the
combined count of containers and refined pairs is at most `m/(2·10⁹)`.
The exact-size step is the 102/103 one: `P(large) < 1/4`, and
`P(short) < 1/4` by `bernoulli_card_hoeffding` at `ηN/2`.

## How the lemmas imply the target

In the order of `visible_gap_78_of_inputs` (B5):

1. Put `M = host78 N = ⌊N/(1 − δ − η)⌋`, `m = √M ≥ 2^360`, `k = seedSize M τ`.
2. `cover_7_of_inputs` (A4) gives `𝒞`. Its log count is at most `coverLog + recordLog`, its
   members have size at most `(1 + 7τ)m`, and it covers every Sidon set of size `≥ k`.
3. In `C ∈ 𝒞`, `refined_leaf` and `refined_count` (B2) give leaves `(F, U)` with
   `|F| ≤ 64m^{27/32}` and at most `exp(refinedLog m)` of them. The accepted `leaf_census`
   at level `⌈m^{5/32}⌉` gives the graph `G` on `U`, and its degree and quadruple bounds are
   the hypotheses `hedges`, `hquads` of `graph_size_96`.
4. `α(G) ≤ (1 + 52m^{-1/8})m` follows from the accepted `card_le_of_few_additiveQuadruples`.
   `graph_size_96` (B3) gives `|U| < (1 + 96λ)m` whenever `α(G) ≥ (1 − λ)m`, and
   `|U| ≤ |C| ≤ (1 + 7τ)m` always holds. These are exactly the hypotheses of `pair_tail_78`.
5. For each leaf, a surviving Sidon set of size `≥ k` gives `α(G_q) ≥ k − |F|`.
   `indep_tail` (B1) bounds the probability by `y^{−(k−64m^{27/32})}(A²/B)^α(B/A)^n`.
6. `finite_union_bound` over `𝒞 ×` leaves, then `pair_tail_78` (B4), give
   `P(large) < 1/4`. `short_probability` (copy from 102/103) gives `P(short) < 1/4`.
7. Some outcome is neither large nor short. The accepted `trim_survivors` and
   `ell_lt_of_host` then give `ℓ(N) < (77/78)√N`.

Stage 1 alone (A1–A5) already gives **`visible_gap_89`** (`88/89` at `2^720`). It uses the
`K = 7` cover with the accepted canonical `container_tail` and `entropy_and_error_103`
(same `gap`, `tail`, `reserve`, `δ = (τ + g)/(1 − 7τ)`). It is a milestone that improves on
102/103 before any of stage 2. Arithmetic (by hand, exact):
`Erdos530Gap103.delta = 20842/484375 = (τ + g)/(1 − 35τ/4)` gives
`τ + g = 20842·93/(484375·128)`, so `δ₇ = (τ + g)·32/25 = 31263/781250 ≈ 0.0400166`.
Then `(1 − δ₇ − 10⁻⁹)(88/89)² ≈ 0.938532 > (31/32)² = 0.938477`. The `container_tail`
side condition `(1 − 2δ) + δ(1 + 7τ) + err + tail ≤ 1 − τ` is `δ(1 − 7τ) ≥ τ + g`, an equality.

## Reused unchanged (accepted, imported)

From `Erdos530Gap103`: `incidence` (the incidence lemma, constants `(1/3, 18, 183)`),
`exceptional_card_32` and `initialFamily` (the initial row), `leaf_census`, `leaf_count`
(as a model), `entropy_and_error_103`, `tau`, `coord`, `iso`, `isoR`, `host`,
`adjacentPairs`, `edgeFreeQuadruples`, `leaves`, `recordLog`, and the `rounding` and
`missing_energy` proofs (as templates).

From `Erdos530Gap`: `container_tail`, `bernoulli_card_hoeffding`, `trim_survivors`,
`ell_lt_of_host`, `finite_union_bound`, `deletionLaw`, `deleted`, `containsSidon`,
`seedSize`, `coverLog`, `card_le_of_few_additiveQuadruples`, `Refinement.follow`,
`signed_collision_le` (model for B3c), and the `Window*` chain (model for B3d).

**What changes.**

* **Kernel.** `(q, H, β) = (24, 5, 3/10)`, not `(24, 7, 8/25)`.
* **Score.** Complementary endpoint weights (`score`, note (1)) replace `W/2 + v`. There is
  no charge term in `second_occurrence`.
* **Grid test.** Per-block charges, every admissible peak and both orientations, with margin
  `15/1000`. The 102/103 test used one charge per centre.
* **Exceptional coefficient.** `s = 7.999` gives `K = 7` instead of `35/4`.
* **Tail.** The deletion tail is now the exponential moment over refined pairs at level
  `⌈m^{5/32}⌉`, not the canonical `container_tail`.

## The lemmas

Line numbers refer to `Plan.lean` at the original plan commit `19e69af`. Estimates are in
agent turns (about one hour each) for a member who knows the 102/103 files. "Deps" lists
what must be accepted first.

| Brief | Lemma (`Plan.lean`) | Source | Deps | Estimate |
|---|---|---|---|---|
| A1 | `second_occurrence` | note §1 (1), sum before (2) | — | Proved in `Charging.lean` |
| A2 | `missing_energy` (l. 112) | note §1, display before (2) | — | **proved** in `Energy.lean` (t-67ffc3cb35): `missing_energy_of_kernel` generalises the 103 proof over an even kernel; the 103 file is left unchanged |
| A3a | `rounding` (l. 150) | note §2 ¶1–3 | — | **proved** in `Rounding.lean` (energy part: the 103 common-rounding identity over the new kernel; score part: floor/ceiling bound `q|y−a| ≥ r−2`, monotone profile) |
| A3b | `grid_lower` | note §2 (3), `check.py` | — | **proved** in `GridLower.lean` (A3b-0…A3b-4, see "Certificate" below) |
| A3c | `seed_lower` | note §2 last ¶ | A3a, A3b | **proved** in `Main89.lean`, by `seed_lower_of_grid : GridLowerUpTo 768 → …` (`SeedLower.lean`) applied to `grid_lower` |
| A4 | `few_outsiders_of_inputs` (l. 196), `cover_7_of_inputs` (l. 215) | note §1–2, Theorem 1 | A1–A3 (as inputs) | **proved** in `Cover.lean` (copy of `Erdos530Gap103.few_outsiders_of_inputs` / `cover_35_4_of_inputs`; the identity isometry for vertices with no double occurrence; arithmetic `s + ε − 1 + R/m < 7`) |
| A5 | `visible_gap_89_of_inputs` (l. 231) | note §3 (canonical deletion) | A4 | **host part proved** in `Host.lean` (t-e31171d576): `visible_gap_89_of_cover` takes the conclusion of `cover_7_of_inputs` as hypothesis `Cover7`; `Plan.lean` applies it to `cover_7_of_inputs`. **`visible_gap_89` itself is proved** in `Main89.lean` |
| B1 | `indep_tail` (l. 241) | upper-threshold §5 Lemma 2 + Markov | t-74d6da052f | **Proved** in `IndepTail.lean` (t-ca2a676774); `Plan.lean` imports it and `indepTail_holds` (Assembly.lean) discharges `IndepTail` |
| B2 | `refined_count` (l. 261), `refined_leaf` (l. 270) | upper-deletion-constant §4 (6) | — | Proved in `Refined.lean` using the general level bound in `Erdos530Gap103/Recorded.lean` |
| B3 | `graph_size_96` (l. 283) | upper-deletion-constant §4, Theorem 5 (7) | — | **Proved**, split B3a–B3e below (`GraphSize.lean`, `SignedCount.lean`, `Selection.lean`, `WindowTransfer.lean`): `graphSize96_holds : GraphSize96` |
| B4 | `pair_tail_78` (l. 314) | note §3 + `tail78_check.py` | — | Proved in `Parameters.lean` |
| B5 | `visible_gap_78_of_inputs` (l. 342) | note §3 | all | **Proved** in `Assembly.lean` (t-ffcb25db9a): `visible_gap_78_of_parts` takes the cover (`Cover7`) and the five stage-2 statements, copied verbatim as `IndepTail`, `RefinedCount`, `RefinedLeaf`, `GraphSize96`, `PairTail78`, as hypotheses; `Plan.lean` applies it to `Inputs`. The stage-2 constants moved to `Constants.lean` |

### B3, split

`graph_size_96` is Theorem 5 of `upper-deletion-constant/NOTES.md` §4. Its hypotheses are
the conclusions of `leaf_census` at level `L`. It splits into:

* **B3a** (8): `∑_{d>0} C(r_A(d), 2) ≤ |A| + 3 e(A)` for any finite `A ⊆ ℕ`, where `e(A)`
  counts additive quadruples. This is pure combinatorics. Starter-sized, 1 turn.
* **B3b** (9)–(10): `e(U) ≤ 40 m^{69/32}`, `∑ r_U(d)² ≤ 246 m^{69/32}`,
  `∑ r_U^+(y)² ≤ 496 m^{69/32}`, and `∑_{x∈U\S} R_S(x) ≤ 568 m^{29/16}` for an
  independent `S`. These use B3a, the edge count `hedges` and the quadruple count `hquads`.
  2 turns.
* **B3c** (11): the signed count for a seed with repeated differences. It generalises the
  accepted `Erdos530Gap.signed_collision_le` (Sidon seeds) to `Q₀ = ∑ W(d/λM)(1 − r_S(d))`,
  with error `18000 m^{29/16}`. **Proved** in `SignedCount.lean`:
  `signed_collision_le_18000` (`∑_{x∈B} Row.score M λ S x ≤ b(b−1) + signedMissing M λ S +
  18000 m^{29/16}` for an independent `S ⊆ U` and any `B ⊆ U∖S`, with the hypotheses of
  `graph_size_96`), from the weight-free `weighted_signed_collision_le`. The row is the
  accepted `Erdos530Gap.Row` (`peak = 491/25`, `W(0) = 282492/2500`).
* **B3d** (12): the uniform window transfer with signed multiplicities, at the `R = 100,
  s = 48`, `r = 1/100` row. The Lean statement is `WindowTransfer` in `Selection.lean` (see
  B3e). **Proved**: `windowTransfer_holds` in `WindowTransfer.lean`, from three new files.
  * `WindowSigned.lean`: the accepted `Window*` chain was stated for Sidon seeds only
    (`WindowEnergy.triangular_sum`). Here the window identity is proved for any finite
    `S ⊆ [1, M]`, `∫ count² = |S| h + 2h ∑_d r_S(d)(1 − d/(Mh))₊` (`integral_count_sq`), and
    with it `energy_add_signed_le`, `signedTent_le`, `signedMissing_le`: the estimates of
    `missingTent_le` and `missing_le` with the same right sides for `Q₀ = signedMissing`.
  * `WindowSignedComparison.lean`: the smoothing bound. `density_error` gives
    `∫ (f − κ)² ≤ (2001/1000) λ` once `excess M S = ∑_d (r_S(d) − 1)₊ ≤ λ² M / (2·10¹⁴)`,
    and `window_comparison_signed` is `Erdos530Gap.window_comparison` with `Q₀` under that
    hypothesis. `excess_le` (`WindowTransfer.lean`) bounds the excess of an independent seed
    by `34 m^(47/32)` from B3a, `e(S) ≤ Q₄` and `hquads`.
  * `WindowMargin.lean`: `row_margin_100`, `48 + Row.peak/100 < Row.lowerScore τ κ z`. The
    accepted `row_margin` has allowance `1/10000`, and its cell `[2, 3]` fails at `1/100`
    (squared margin about −16.76), so the rational cell test is rerun with ends `j/8` (`j ≤ 24`),
    then `4, …, 50` (72 cells, `decide +kernel`, least squared margin 32). The row, the
    quadrature and the variance bound are the accepted ones.
  The private lemmas of the accepted `Erdos530Gap/Window*.lean` files are used through
  `open private`, so those files are unchanged.
* **B3e**: the selection of `B`, the contradiction with (11), and the reflection
  `a ↦ M + 1 − a` for the right half. **Proved** in `Selection.lean`:
  `graph_size_96_of_transfer : WindowTransfer → GraphSize96`, conditional on (12) only.
  `WindowTransfer` (same file) is the statement B3d has to prove:
  `(48 + Row.peak/100)·(λ m) < Row.score M λ S x − signedMissing M λ S / (48 λ m)` for an
  independent `S ⊆ U` with `|S| = seedSize M λ = ⌈(1 − λ)m⌉`, every `x ∈ U ∖ S` with
  `2x ≤ M + 1`, and the hypotheses of `graph_size_96`. `Main78.lean` states
  `graph_size_96` with its hypotheses written out and proves it by `graphSize96_holds`
  (B3d with B3e).
  The selection is deterministic, not random: `⌈b₀⌉` points of the left half when
  `Q₀ ≥ 0` and `⌊b₀⌋` points when `Q₀ < 0` (`card_lt_of_signed_collision`; `Q₀` is signed,
  so the sign decides which rounding keeps `|B|·Q₀/b₀ ≥ Q₀`). The error of (11) is at most
  half of the slack `b₀ · (g_*/100) λ m` of (12) (`error_le`:
  `(2946/625)·(4·10⁻⁶)²·2^48 > 21228 > 18000`). The reflected graph is
  `G.comap (M + 1 − ·)`, whose adjacent pairs and edge-free quadruples on the reflected
  set inject into those of `G` on `U`.

## Certificate: how the finite checker enters Lean (A3b)

The 102/103 grid certificate is `Erdos530Gap103/GridData/C00…C12` plus `GridCheck`,
`GridBridge` and `GridQuadratic`. It has **one charge vector per centre** (385 vectors,
16-bit hex). The kernel evaluates `gridCheck` with `decide +kernel`, about 200 s per
32-centre shard and 40 kernel-minutes in total.

The 77/78 checker (`upper-smaller-k2/check.py`) is different. It subdivides the admissible
peaks of each centre into blocks, and it proposes a fresh charge vector by projected gradient
whenever the centre's vector fails a block. **Measured this turn**
(`experiments/erdos530/upper-smaller-k2/count_vectors.py`, log `count_vectors.log`; run
`python3 -I count_vectors.py check.py 0 1 2 5 10 20 40 60 80 100 120 150 200 250 300 350 384`
from that folder; 17 sampled centres in 0…384) shows
599 blocks and **706 integer products `G a`**, about **37 charge vectors per centre**. That
is about 14,500 vectors for the full row (the note reports 14,550 blocks). Stored and
checked like 102/103, that would be about 50 MB of Lean source and about 25 kernel-hours.
That is not acceptable for `check.sh`.

So `grid_lower` is brought into Lean by `decide +kernel` on a **verified table**, but in a
new format. The checked statement is (3): `u^T G u + 2 Z^T u ≥ 2 A l − a^T G a` for
`l = min_j [(G a)_j + Z_j]`. The algebra in `Erdos530Gap103/GridQuadratic.lean` is reused
unchanged. Only the table and the boolean checker are new.

* **A3b-0 (experiment, do first).** Change the generator to cut the number of distinct
  products. Options, in order of preference:
  1. Keep one base vector `a_i` per centre, and certify each failing block with
     `a_i + δ` where `δ` is supported near the peak. Then `G(a_i + δ) = G a_i + G δ`, and
     `G` is banded (half-width `qH = 120`), so a block costs `O(|supp δ| · 240)`, not a full
     product.
  2. Share vectors across neighbouring centres. One vector can be tried on all blocks of
     centres `i ± c`.
  3. Use the reflection `j ↦ 768 − j` (centres `385…768`) and the zero-profile row for far
     peaks, which check.py already does.

  **Acceptance criterion:** a certificate of total kernel time at most 60 min on one core
  (measured with Python's integer replay times the 102/103 ratio), and the full row passing
  with margin `> 32 + 15/1000`.
* **A3b-1.** `gridCheck78` in Lean (`Nat`/`Int` only), with the node scores `nodeScore`
  floored to multiples of `2^{-24}` and integer tent products as in `GridCheck.lean`. 1–2 turns.
  **Done** in `GridCheck.lean` for the box-witness format of A3b-0: `gridCheck78 first last ws
  left right` tests one entry of `row.json`; `GridCheckSample.lean` has two entries. All 113
  entries pass under `decide +kernel` in about one minute of kernel time in total. The file
  also decodes the packed evaluation for one witness (`budgetP_eq`, `blockOK78_iff`) and the
  coverage of an orientation (`peaksOK78_spec`); reading the witness list (`prepared78`) is
  left to A3b-2.
* **A3b-2.** `GridBridge78`: `gridCheck78 i blocks = true` gives (3) for every admissible
  peak in each block. The interval-of-`r` bound (`e_{max(0,l)}` and full weight for
  `h < 0`) is proved here. 2 turns.
  **Proved** in `GridBridge.lean`. From `gridCheck78 first last ws left right = true`,
  `grid_plane_of_check78` gives a supporting plane for each admissible peak at each
  `first ≤ i ≤ last`. Its level comes from a witness in `ws`. For nonnegative mass
  of total at least `31 − 10⁻⁵`, `grid_lower_of_check78` gives the strict bound
  `32 + 15/1000 < uᵀGu + 2Zᵀu`, including the zero-profile row.
* **A3b-3.** The data shards (`GridData78/*.lean`, generator in
  `experiments/erdos530/grid-certificate-78/`) and `grid_cells78`. 1 turn once A3b-0 is done.
  **Done**: `gen_shards.py` there writes the 113 entries of `row.json` to
  `GridData78/C00.lean … C03.lean` (one `group<k> : gridCheck78 … = true := by decide +kernel`
  per entry, about a minute of kernel time per shard), and `GridCells.lean` proves
  `grid_cells78 (i : ℕ) (hi : i ≤ 384) : ∃ first last ws left right, first ≤ i ∧ i ≤ last ∧
  gridCheck78 first last ws left right = true`. A3b-4 combines it with A3b-2's implication.
* **A3b-4.** `grid_lower` from A3b-2/3, with the reflection for `i > 384` and the
  `(31 − 10⁻⁵)` mass step of `grid_lower_of_certificate`. 1 turn.
  **Proved** in `GridLower.lean`: `grid_bridge78 : GridBridge78` restates A3b-2's
  `grid_lower_of_check78` (on a centre interval where `gridCheck78` is `true`, the inequality
  of `grid_lower` holds at each of its centres; the mass bound is part of it, since the
  checker's budget contains `31 − 10⁻⁵`), `grid_lower_of_bridge : GridBridge78 →
  GridLowerUpTo 768` combines it with `grid_cells78` and the reflection `grid_lower_of_half`
  of `SeedLower.lean` (`nodeScore_reflect`, `fLow_reflect`, `admissible_reflect`), and
  `grid_lower` is the plan's statement. `GridLowerUpTo top` is the statement of `grid_lower`
  at the centres `0 ≤ i ≤ top`.

The other finite inputs use `norm_num` on rationals: the constants `(1/3, 18, 183)`
(already in `incidence`), the comparison in (2) at `m = 2^240`, `s + ε − 1 + R/m < 7`, the
whole of B4 after reduction to `m = 2^360`, and the squared comparison
`(31/32)² < (1 − δ − η)(77/78)²`. No `native_decide` anywhere.

## Briefs the operator can open as tasks

Each brief names its lemma in `Plan.lean`. Its criterion is that the lemma's exact
statement (copied from `Plan.lean`, closed by an `example` through `import ErdosSwarm`) is
proved in a new file imported from `ErdosSwarm.lean`, with `scripts/check.sh` passing, no
`sorry`/`native_decide`, and nothing in `Results.lean`.

1. **A1** `Erdos530Gap78/Charging.lean` proves `second_occurrence`. The shared definitions
   of `kernel`, `profile`, `psi`, `score` and `missingWeight` are in `Erdos530Gap78/Data.lean`.
2. **A2** `missing_energy` for the new kernel. *Starter-friendly* if split as A2a
   (generalise the 103 proof over a decreasing even kernel with knots on the mesh) and A2b
   (instantiate).
3. **A3a** `rounding`.
4. **A3b-0** the certificate experiment above (offline, Python; no Lean). Submit the
   generator, its log and the measured kernel-time estimate.
5. **A3b-1 … A3b-4** after A3b-0 is accepted.
6. **A3c** `seed_lower` after A3a and A3b. Done (`Main89.lean`).
7. **A4** `few_outsiders_of_inputs` + `cover_7_of_inputs` (with A1–A3 as `inputs`; it can
   start at once).
8. **A5** `visible_gap_89_of_inputs`, with A4 as input. Done: `Host.lean` proves
   `visible_gap_89_of_cover` and `Main89.lean` proves `visible_gap_89` (both imported from
   `ErdosSwarm.lean`).
9. **B1** `indep_tail`, after t-74d6da052f is accepted.
10. **B2** `Refined.lean` proves `refined_count` and `refined_leaf`.
11. **B3a**, a *starter* (pure combinatorics), then **B3b**, **B3c**, **B3d**, **B3e**.
12. **B4** `pair_tail_78`.
13. **B5** `visible_gap_78_of_inputs`. It can start at once, with every other lemma as
    `inputs`.

The `inputs` structures (`OutsiderInputs`, `CoverInputs`, `Inputs`) let A4, A5 and B5 be
proved before their inputs, as was done for 102/103.
