import ErdosSwarm.Erdos530Gap.Assembly
import ErdosSwarm.Erdos530Gap428.Data
import Batteries.Tactic.OpenPrivate

/-!
# Proof plan for the 427/428 upper bound in Erdős #530

The eight numbered lemmas are the outstanding proof tasks. Their files live in
`ErdosSwarm/Erdos530Gap428/` and share the definitions in `Data.lean`.
`visible_gap_428_of_inputs` proves their implication for the real-set function ℓ.

Sections 1–4 of `experiments/erdos530/upper-smaller-k/NOTES.md` supply the row and
deletion constants. At deficit σ = 1/135 the exceptional coefficient is s = 36.89
and the covering coefficient is K = 35.9. This row uses 1,891 center cells and
3,782 witness nodes. The other 1,501 cells of the published 3,392-cell certificate
give the 1/100 row and its saving of 1/511.

* The new `Coin` and `SignedCount` replace the fixed-orientation signed count.
  One random cut and one fair coin give a single collision budget for the host.
* `WindowEnergy` and `WindowDuality` replace the comparison with the five-window row.
  They retain the energy of the actual seed. `WindowInterpolation`, `GridConvolution`
  and `RowCertificate` check a signed grid measure chosen separately at each center.
* `Parameters` supplies the entropy estimate at m ≥ 2^181. Assembly uses
  δ = 20081/1982000, η = 10⁻⁸, M = ⌊N/(1−δ−η)⌋ and z = 1/50000.
  The strict trimming comparison gives c = 1/428 at N ≥ 2^362.
* `Erdos530Gap/Kernel`, `DeletionKernel`, `Interval`, the refinement modules,
  `Hoeffding` and `Fingerprint` supply the same estimates. The accepted `container_tail`
  applies at this δ. Its proof is in §§1–3 of
  `experiments/erdos530/upper-canonical-deletion/NOTES.md`. The fingerprint sampler
  comes from Phal and Gemini's Lemma 4.4.
  [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

Each implementation can import `Data.lean`. `SignedCount.lean` also imports `Coin.lean`,
and `RowCertificate.lean` imports `GridConvolution.lean`. As each proof lands, its
module import replaces the matching declaration here. Once all eight are present,
the composition below belongs in `Assembly.lean` and the final theorem in `Main.lean`.

The library root excludes the plan. Building it explicitly checks the interfaces and
the conditional proof. The unconditional theorem still uses the eight planned inputs.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset MeasureTheory ErdosSwarm.Erdos530Gap

noncomputable section

set_option exponentiation.threshold 1024

/-- 1. `Coin.lean`. For a fixed cut, sum the two coin outcomes for one
ordered pair. Opposite orientations prescribe an unordered sum. Count its
distinct members on the restricted side, including coincident summands. -/
theorem fair_coin_pair (S : Finset ℕ) (hsid : IsSidon (S : Set ℕ))
    (left : ℕ → Bool) {x y : ℕ} (hxy : x ≠ y) :
    (shifts S left true x ∩ shifts S left true y).card +
      (shifts S left false x ∩ shifts S left false y).card ≤ 2 := by
  sorry

/-- 2. `SignedCount.lean`. Equation (1) for the whole exceptional set.
Sum the pair lemma on missing signed differences, and average over cuts.
One may partition [19,116] at the finitely many host coordinates and use
interval lengths as probabilities. The difference of two CDF values gives
the cut mass between the coordinates, yielding the two lines of (2). -/
theorem cut_collision_le (pairs : type_of% @fair_coin_pair)
    {M : ℕ} {S B : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ exceptional M sigma S) :
    ∑ x ∈ B, (score M S x - (peak : ℝ) * (scale M / 10000)) ≤
      (B.card : ℝ) * ((B.card : ℝ) - 1) + missing M S := by
  sorry

/-- 3. `WindowEnergy.lean`. Equation (3). Apply the positive-difference
window identity separately at the eight widths. Both orders use the same
positive difference and the diagonal contributes S.card · W(0). The host
bound and the exact ceiling give S.card ≤ √M and the indicated allowance. -/
theorem missing_energy_le {M : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma) :
    2 * missing M S / (scale M) ^ 2 + seedEnergy S (pos M) (scale M) ≤
      135 * (area : ℝ) + (centerWeight : ℝ) / 10 ^ 14 := by
  sorry

/-- 4. `WindowDuality.lean`. Equation (5) without the common local-score
term. For each tent, integrate the square of the difference of the two
weighted box sums and expand it. This permits negative grid charges and
coincident locations. The accepted window box integrals apply. -/
theorem tent_dual (S : Finset ℕ) (y : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (a : Node → ℤ) :
    2 * (∑ k ∈ S, potential a (y k)) / b - (gridEnergy a : ℝ) ≤
      seedEnergy S y b := by
  sorry

/-- 5. `WindowInterpolation.lean`. Reduce the continuous potential bound
to both endpoints of each cell. In grid coordinates W is affine on each cell.
The envelope of affine lines is concave there for each direction. Use the
two CDF bounds for both endpoints and the smaller ordinate at j = i. -/
theorem interpolate_grid {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 135) :
    ∃ i : Cell, i.val = ⌈28 * min t (135 - t)⌉₊ ∧
      ∀ (a : Node → ℤ) (c : ℚ), (∀ j, c ≤ ordinate i j + gridPotential a j) →
        ∀ y ∈ Set.Icc (0 : ℝ) 135, y ≠ t →
          (c : ℝ) ≤ (s : ℝ) * localScore t y + potential a (shifted t i y) := by
  sorry

/-- 6. `GridConvolution.lean`. An exact evaluator for the matrix product.
Prove the tent identity by splitting k into k ≤ j and j < k. The width-one
tent contributes only its diagonal. Computing all prefixes once leaves
a constant number of integer operations per tent and node. The step
hypothesis lets a checker supply prefix arrays and verify adjacent entries. -/
theorem grid_convolution (a : Node → ℤ) (P H : PrefixIndex → ℤ)
    (hzero : P 0 = 0 ∧ H 0 = 0)
    (hstep : ∀ k : Node, P k.succ = P k.castSucc + a k ∧
      H k.succ = H k.castSucc + (k.val : ℤ) * a k) (j : Node) :
    prefixPotential P H j = gridPotential a j := by
  sorry

/-- 7. `RowCertificate.lean`. Equation (6), entirely in ℚ. Generate integer
charges from the 1/135 row in check.py, then verify the nodal inequalities
and signed quadratic cost by exact arithmetic in Lean. Cache the two directional
scores by distance and the two prefix arrays by center. Shard by center range
and clear denominators before kernel-checking the integer inequalities. The 7,151,762
charges can be generated in batches. The floating solve supplies the witnesses. The
checker reports surplus at least 175/1000 after division by 2s, including both endpoints. -/
theorem row_certificate (conv : type_of% @grid_convolution) (i : Cell) :
    ∃ (a : Node → ℤ) (c : ℚ), 0 < c ∧ (∀ j, c ≤ ordinate i j + gridPotential a j) ∧
      2 * s * (s + peak / 10000) <
        2 * 134 * c - gridEnergy a - 135 * area - centerWeight / 10 ^ 14 := by
  sorry

/-- 8. `Parameters.lean`. The two analytic estimates in §4 at m₀ = 2¹⁸¹.
For the entropy divide by m, use antitonicity of log(m)/m^(1/4) above exp(4)
and evaluate the terms at m₀. In particular the 4/3 power of this log ratio
bounds the first term. The endpoint error is at most 104/(3·2^22) + 64/2^45.
The entropy divided by m is at most 2⁻³⁷ + 256/2^181 + 96·181·(7/10)·16/(19·2^45). -/
theorem entropy_and_error {M : ℕ} (hm : (2 : ℝ) ^ 181 ≤ Real.sqrt M) :
    intervalError (Real.sqrt M) + tail < gap ∧
      coverLog M sigma + refinementLog (Real.sqrt M) <
        (tail ^ 2 - reserve) * Real.sqrt M := by
  sorry

/- The following implications give the implementation of the new assembly.
The fields only mention the *types* of the eight numbered declarations. -/

/-- The seven inputs for the one-step covering. -/
structure CoverInputs : Prop where
  pairs : type_of% @fair_coin_pair
  count : type_of% @cut_collision_le
  missingBudget : type_of% @missing_energy_le
  duality : type_of% @tent_dual
  interpolation : type_of% @interpolate_grid
  convolution : type_of% @grid_convolution
  certificate : type_of% @row_certificate

/-- The host calculation also uses the entropy bound at the new threshold. -/
structure Inputs : Prop extends CoverInputs where
  entropy : type_of% @entropy_and_error

private theorem pos_mem {a M : ℕ} (ha : a ∈ host M) : pos M a ∈ Set.Icc (0 : ℝ) 135 := by
  obtain ⟨ha₁, haM⟩ := mem_Icc.mp ha
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha₁
  have haM' : (a : ℝ) ≤ M := by exact_mod_cast haM
  have hl : 0 ≤ ((a : ℝ) - 1/2) / M := div_nonneg (by linarith) hm.le
  have hr : ((a : ℝ) - 1/2) / M ≤ 1 := (div_le_iff₀ hm).mpr (by linarith)
  constructor <;> unfold pos Row.position <;> linarith only [hl, hr]

private theorem shifted_energy (S : Finset ℕ) (y : ℕ → ℝ) (t b : ℝ) (i : Cell) :
    seedEnergy S (fun a => shifted t i (y a)) b = seedEnergy S y b := by
  have h (v w : ℝ) : |shifted t i v - shifted t i w| = |v - w| := by
    by_cases ht : t ≤ 135/2
    · simp only [shifted, if_pos ht]
      congr 1
      ring
    · simp only [shifted, if_neg ht]
      rw [show (i.val : ℝ) / 28 + (t - v) - (i.val / 28 + (t - w)) = -(v - w) by ring,
        abs_neg]
  simp only [seedEnergy, W, weight, h]

private theorem missing_nonneg (M : ℕ) (S : Finset ℕ) : 0 ≤ missing M S := by
  apply sum_nonneg
  intro d _
  norm_num [W, weight, windows]
  positivity

/-- Compose (3), (5), the cell interpolation and (6) at an actual outsider.
The seed has normalized mass at least 134. Reflection and translation preserve its energy. -/
private theorem local_bound (inputs : CoverInputs) {M x : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma)
    (hx : x ∈ exceptional M sigma S) :
    (s : ℝ) * scale M + missing M S / ((s : ℝ) * scale M) <
      score M S x - (peak : ℝ) * (scale M / 10000) := by
  let b := scale M
  let t := pos M x
  obtain ⟨hxH, hxS⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  have hm₀ : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num [sigma]) hm
  have hb : 0 < b := mul_pos (by norm_num [sigma]) hm₀
  have hs : 0 < (s : ℝ) := by norm_num [s]
  obtain ⟨i, _, hcell⟩ := inputs.interpolation (pos_mem hxH)
  obtain ⟨a, c, hc, hnodes, hrow⟩ := inputs.certificate inputs.convolution i
  let P := ∑ k ∈ S, potential a (shifted t i (pos M k))
  have hne (k) (hkS : k ∈ S) : pos M k ≠ t := by
    intro he
    have hM : (M : ℝ) ≠ 0 := by
      exact_mod_cast (show M ≠ 0 by have h := mem_Icc.mp hxH; omega)
    change 135 * (((k : ℝ) - 1/2) / M) = 135 * (((x : ℝ) - 1/2) / M) at he
    field_simp [hM] at he
    have : k = x := by exact_mod_cast (show (k : ℝ) = x by linarith)
    exact hxS (this ▸ hkS)
  have hsum := sum_le_sum (s := S) fun k hkS =>
    hcell a c hnodes (pos M k) (pos_mem (hS hkS)) (hne k hkS)
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
  change (S.card : ℝ) * c ≤ (s : ℝ) * score M S x + P at hsum
  have hmass : 134 * b ≤ (S.card : ℝ) := by
    rw [hk]
    calc 134 * b = (1 - sigma) * Real.sqrt M := by dsimp [b, scale, sigma]; ring
         _ ≤ _ := Nat.le_ceil _
  have hlevel : 134 * (c : ℝ) ≤ ((s : ℝ) * score M S x + P) / b := by
    apply (le_div_iff₀ hb).mpr
    have h := mul_le_mul_of_nonneg_right hmass (show 0 ≤ (c : ℝ) by exact_mod_cast hc.le)
    linarith only [hsum, h, mul_right_comm 134 (c : ℝ) b]
  have hdual := inputs.duality S (fun k => shifted t i (pos M k)) hb a
  rw [shifted_energy] at hdual
  change 2 * P / b - (gridEnergy a : ℝ) ≤ seedEnergy S (pos M) b at hdual
  have hr : 2 * (s : ℝ) * (s + peak / 10000) <
      2 * 134 * (c : ℝ) - gridEnergy a - 135 * area - (centerWeight : ℝ) / 10 ^ 14 := by
    exact_mod_cast hrow
  have hbudget := inputs.missingBudget hm hS hsid hk
  change 2 * missing M S / b ^ 2 + seedEnergy S (pos M) b ≤ _ at hbudget
  rw [add_div] at hlevel
  rw [mul_div_assoc] at hdual
  have hnorm : 2 * (s : ℝ) * (s + peak / 10000) + 2 * missing M S / b ^ 2 <
      2 * ((s : ℝ) * score M S x / b) := by
    linarith only [hlevel, hdual, hbudget, hr]
  have hmul := mul_lt_mul_of_pos_right hnorm (sq_pos_of_pos hb)
  have hclear : 2 * (s : ℝ) * (s + peak / 10000) * b ^ 2 + 2 * missing M S <
      2 * ((s : ℝ) * score M S x) * b := by
    calc
      _ = (2 * (s : ℝ) * (s + peak / 10000) + 2 * missing M S / b ^ 2) * b ^ 2 := by
        rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hb.ne')]
      _ < (2 * ((s : ℝ) * score M S x / b)) * b ^ 2 := hmul
      _ = _ := by field_simp [hb.ne']
  have hq : missing M S / ((s : ℝ) * b) <
      score M S x - (peak : ℝ) * (b / 10000) - (s : ℝ) * b := by
    apply (div_lt_iff₀ (mul_pos hs hb)).mpr
    nlinarith only [hclear]
  change (s : ℝ) * b + missing M S / ((s : ℝ) * b) < _
  linarith only [hq]

/-- The accepted ceiling-size subset argument uses a single collision budget
for the full exceptional set. -/
private theorem few_exceptions (inputs : CoverInputs) {M : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma) :
    ((exceptional M sigma S).card : ℝ) < (s : ℝ) * scale M := by
  have hm₀ : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num [sigma]) hm
  have hM : 0 < M := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hm₀
  exact card_lt_of_collision
    (mul_pos (by norm_num [s]) (mul_pos (by norm_num [sigma]) hm₀)) (missing_nonneg M S)
    (fun _ hx => local_bound inputs hm hS hsid hk hx) (fun _ hB => inputs.count inputs.pairs hM hS hsid hB)

/-- This subfamily inherits the accepted count. Every retained extension has
the sharpened size. Membership in the original family alone gives coefficient 96. -/
def fingerprintFamily (M : ℕ) : Finset (Finset ℕ) :=
  (fingerprints M sigma).filter fun T =>
    ((extension M T).card : ℝ) ≤ (1 + K * sigma) * Real.sqrt M

open private prob_extension_le exists_small_sample triples support supports
  support_properties excludes_extension from ErdosSwarm.Erdos530Gap.Fingerprint in
/-- Use the accepted sampler at the point where it excludes every outsider in X.
Its public wrapper discards that information when it rounds the coefficient to 96.
Here |S| < (1−σ)m + 1 and |E| < sσm. The allowance (K−s+1)σm = σm/100
pays for the ceiling in |S|. -/
private theorem fingerprint (inputs : CoverInputs) {M : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma) :
    ∃ T ∈ fingerprintFamily M, T ⊆ S ∧ S ⊆ extension M T := by
  classical
  let m := Real.sqrt M
  let q := fingerprintRate M sigma
  let E := exceptional M sigma S
  let X := host M \ (S ∪ E)
  change 10 ^ 14 / sigma ^ 2 ≤ m at hm
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num [sigma]) hm
  have hM : 2 < (M : ℝ) := by
    have hsq : m ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
    norm_num [sigma] at hm
    nlinarith only [hm, hsq, sq_nonneg (m - 2)]
  have hlog := Real.log_pos (by linarith : 1 < (M : ℝ))
  have hceil : (S.card : ℝ) < (1 - sigma) * m + 1 :=
    hk ▸ Nat.ceil_lt_add_one (mul_nonneg (by norm_num [sigma]) hm₀.le)
  have hsize : (S.card : ℝ) ≤ m := by
    norm_num [sigma] at hm hceil
    linarith
  have hxdata {x : ℕ} (hx : x ∈ X) : x ∉ S ∧ sigma * m / 10000 ≤ (tripleCount S x : ℝ) := by
    obtain ⟨hxH, hxU⟩ := mem_sdiff.mp hx
    have hxs : x ∉ S := fun h => hxU (mem_union_left _ h)
    exact ⟨hxs, le_of_not_gt fun h =>
      hxU (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH, hxs⟩, h⟩))⟩
  obtain ⟨T, hTS, hTcard, hTX⟩ :
      ∃ T ⊆ S, (T.card : ℝ) ≤ 2 * q * m ∧ ∀ x ∈ X, x ∉ extension M T := by
    by_cases hq : q < 1
    · have hv : 0 < 3240000 * Real.log M / (sigma * m) := by unfold sigma; positivity
      have hqpos : 0 < q := Real.rpow_pos_of_pos hv _
      let p : unitInterval := ⟨q, hqpos.le, hq.le⟩
      have hcube : q ^ 3 = 3240000 * Real.log M / (sigma * m) := by
        change (_ ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
        rw [← Real.rpow_mul_natCast hv.le]; norm_num
      apply exists_small_sample p hM hm₀ hqpos hsize (sdiff_subset (s := host M))
      intro x hx
      obtain ⟨hxs, ht⟩ := hxdata hx
      have hexp : 2 * Real.log M ≤ q ^ 3 * (tripleCount S x : ℝ) / 162 := calc
        _ = q ^ 3 * (sigma * m / 10000) / 162 := by rw [hcube]; field_simp [sigma]; ring
        _ ≤ _ := by gcongr
      calc
        _ ≤ Real.exp (-q ^ 3 * (tripleCount S x : ℝ) / 162) := prob_extension_le p hsid hxs
        _ ≤ Real.exp (-(2 * Real.log M)) := Real.exp_le_exp.mpr (by linarith only [hexp])
        _ = 1 / (M : ℝ) ^ 2 := by
          rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by linarith : 0 < (M : ℝ))]
          ring
    · refine ⟨S, Subset.rfl, hsize.trans (le_mul_of_one_le_left hm₀.le (by linarith)), ?_⟩
      intro x hx
      obtain ⟨hxs, ht⟩ := hxdata hx
      have hp : (0 : ℝ) < (tripleCount S x : ℝ) :=
        (div_pos (mul_pos (by norm_num [sigma]) hm₀) (by norm_num)).trans_le ht
      obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (triples S x).card by exact_mod_cast hp)
      have he : support t ∈ supports S x := mem_image_of_mem _ ht
      exact excludes_extension hxs he (support_properties he).2.1
  have hC : extension M T ⊆ S ∪ E := fun x hx => by
    by_contra h
    exact hTX x (mem_sdiff.mpr ⟨(mem_filter.mp hx).1, h⟩) hx
  have hcard : ((extension M T).card : ℝ) ≤ (S.card : ℝ) + E.card := by
    exact_mod_cast (card_le_card hC).trans (card_union_le _ _)
  have hE := few_exceptions inputs hm hS hsid hk
  change (E.card : ℝ) < (s : ℝ) * (sigma * m) at hE
  have hc : ((extension M T).card : ℝ) ≤ (1 + K * sigma) * m := by
    norm_num [sigma, K, s] at hE hceil hm ⊢
    linarith only [hcard, hceil, hE, hm]
  have hold : ((extension M T).card : ℝ) ≤ (1 + 96 * sigma) * m :=
    hc.trans (mul_le_mul_of_nonneg_right (by norm_num [sigma, K]) hm₀.le)
  refine ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hS), hTcard, hold⟩,
    hc⟩, hTS, fun x hx => ?_⟩
  exact mem_filter.mpr ⟨hS hx, Set.IsSidon.subset hsid (insert_subset hx hTS)⟩

/-- The seven covering inputs give Theorem 1 of the note for R = 135.
A Sidon set above the threshold contains an exact seed. Every member of
the larger set extends the resulting fingerprint. -/
theorem covering359_of_inputs (inputs : CoverInputs) {M : ℕ} (hM : 2 ≤ M)
    (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M) :
    (fingerprintFamily M).card ≤ M ^ (⌊2 * fingerprintRate M sigma * Real.sqrt M⌋₊ + 1) ∧
    ((fingerprintFamily M).card : ℝ) ≤ Real.exp (coverLog M sigma) ∧
    (∀ T ∈ fingerprintFamily M, extension M T ⊆ host M ∧
      ((extension M T).card : ℝ) ≤ (1 + K * sigma) * Real.sqrt M) ∧
    ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M sigma ≤ S.card →
      ∃ T ∈ fingerprintFamily M, T ⊆ S ∧ S ⊆ extension M T := by
  obtain ⟨hcount, hexp⟩ := fingerprint_count hM (by norm_num [sigma] : 0 < sigma)
  have hsub : (fingerprintFamily M).card ≤ (fingerprints M sigma).card :=
    card_le_card (filter_subset _ _)
  refine ⟨hsub.trans hcount, le_trans (by exact_mod_cast hsub) hexp,
    fun _ hT => ⟨filter_subset _ _, (mem_filter.mp hT).2⟩, ?_⟩
  intro S hS hsid hk
  obtain ⟨S₀, h₀, hk₀⟩ := exists_subset_card_eq hk
  obtain ⟨T, hT, hT₀, _⟩ :=
    fingerprint inputs hm (h₀.trans hS) (Set.IsSidon.subset hsid h₀) hk₀
  have hTS := hT₀.trans h₀
  exact ⟨T, hT, hTS, fun x hx =>
    mem_filter.mpr ⟨hS hx, Set.IsSidon.subset hsid (insert_subset hx hTS)⟩⟩

/-- The floor uses keep = 98095949009/99100000000. The last bound supplies
the deviation for the existing upper Hoeffding tail on the full host. -/
private theorem host_bounds (N : ℕ) (hN : 2 ^ 362 ≤ N) :
    let M := host428 N
    N ≤ M ∧ M ≤ 2 * N ∧ (2 : ℝ) ^ 181 ≤ Real.sqrt M ∧
      (1 - sigma) * Real.sqrt M < (427 / 428 : ℝ) * Real.sqrt N ∧
      (delta : ℝ) * M + (eta / 2) * N ≤ (M : ℝ) - N := by
  let M := host428 N
  have hu : 0 < keep := by norm_num [keep, delta, eta]
  have hN' : (2 : ℝ) ^ 362 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have hfloor : (M : ℝ) ≤ N / keep := Nat.floor_le (by positivity)
  have hright : (N : ℝ) / keep < M + 1 := Nat.lt_floor_add_one _
  have hleft := (le_div_iff₀ hu).mp hfloor
  have hNM : N ≤ M := by
    apply Nat.le_floor
    apply (le_div_iff₀ hu).mpr
    exact mul_le_of_le_one_right hN₀.le (by norm_num [keep, delta, eta])
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hMN : M ≤ 2 * N := by
    norm_num [keep, delta, eta] at hleft
    exact_mod_cast (show (M : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have hm : (2 : ℝ) ^ 181 ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hN'.trans hNM'
  refine ⟨hNM, hMN, hm, ?_, ?_⟩
  · have hcoef : (1 - sigma) ^ 2 < (427 / 428 : ℝ) ^ 2 * keep := by
      norm_num [sigma, keep, delta, eta]
    have hM₀ := hN₀.trans_le hNM'
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num [sigma]) (Real.sqrt_nonneg _)) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hM₀.le, Real.sq_sqrt hN₀.le]
    calc _ < ((427 / 428 : ℝ) ^ 2 * keep) * M := mul_lt_mul_of_pos_right hcoef hM₀
         _ = (427 / 428 : ℝ) ^ 2 * (M * keep) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hleft (by positivity)
  · have hr := (div_lt_iff₀ hu).mp hright
    change (delta : ℝ) * M + eta / 2 * N ≤ (M : ℝ) - N
    norm_num [keep, delta, eta] at hr ⊢
    linarith only [hr, hNM', hN']

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- Apply the accepted single-container deletion theorem at z = 1/50000
and take a union over the smaller fingerprint family. -/
private theorem large_sidon_probability (inputs : Inputs) (N : ℕ) (hN : 2 ^ 362 ≤ N) :
    let M := host428 N
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M sigma)} < 1 / 4 := by
  let M := host428 N
  let m := Real.sqrt M
  let k := seedSize M sigma
  obtain ⟨hNM, _, hm, _, _⟩ := host_bounds N hN
  have hM : 2 ≤ M := (show 2 ≤ 2 ^ 362 by decide).trans (hN.trans hNM)
  have hscale : 10 ^ 14 / sigma ^ 2 ≤ m := le_trans (by norm_num [sigma]) hm
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  obtain ⟨herr, hbudget⟩ := inputs.entropy hm
  obtain ⟨_, hcount, hsize, hseed⟩ := covering359_of_inputs inputs.toCoverInputs hM hscale
  let bad (T : Finset ℕ) : Set (Mask (host M)) :=
    {ω | containsSidon (extension M T \ deleted (host M) ω) k}
  have hcover : {ω | containsSidon (host M \ deleted (host M) ω) k} ⊆
      ⋃ T ∈ fingerprintFamily M, bad T := by
    rintro ω ⟨S, hS, hsid, hk⟩
    obtain ⟨T, hT, _, hSC⟩ := hseed S (hS.trans sdiff_subset) hsid hk.ge
    refine Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨hT, S, ?_, hsid, hk⟩⟩
    exact fun x hx => mem_sdiff.mpr ⟨hSC hx, (mem_sdiff.mp (hS hx)).2⟩
  have hprob (T) (hT : T ∈ fingerprintFamily M) :
      (deletionLaw (host M) delta).real (bad T) ≤ Real.exp (refinementLog m - tail ^ 2 * m) := by
    obtain ⟨hC, hc⟩ := hsize T hT
    have hc' := hc.trans (mul_le_mul_of_nonneg_right (by norm_num [K, sigma] : 1 + K*sigma ≤ 2) hm₀)
    apply container_tail ⟨refinement_path, refinement_accounting⟩ exists_deletion_kernel
      (@bernoulli_card_hoeffding) hC (le_trans (by norm_num) hm) hc'
      delta (by norm_num [delta]) (by norm_num [tail])
    apply le_trans _ (Nat.le_ceil ((1 - sigma) * m))
    have he := mul_le_mul_of_nonneg_right herr.le hm₀
    change (intervalError m + tail) * m ≤ gap * m at he
    change (1 - 2 * (delta : ℝ)) * m + (delta : ℝ) * (extension M T).card +
      (intervalError m + tail) * m ≤ (1 - sigma) * m
    norm_num [K, sigma, delta, gap] at hc he ⊢
    linarith only [hc, he]
  calc
    _ ≤ ((fingerprintFamily M).card : ℝ) * Real.exp (refinementLog m - tail ^ 2 * m) :=
      finite_union_bound _ _ bad _ _ hcover hprob
    _ ≤ Real.exp (coverLog M sigma) * Real.exp (refinementLog m - tail ^ 2 * m) :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
    _ ≤ Real.exp (-(reserve * m)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change coverLog M sigma + refinementLog m < (tail ^ 2 - reserve) * m at hbudget
      linarith only [hbudget]
    _ < _ := exp_neg_lt_quarter (by norm_num [reserve]; linarith only [hm])

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- The full-host upper tail works with excess ηN/2. -/
private theorem short_probability (N : ℕ) (hN : 2 ^ 362 ≤ N) :
    let M := host428 N
    (deletionLaw (host M) delta).real {ω | (host M \ deleted (host M) ω).card < N} < 1 / 4 := by
  let M := host428 N
  let Ω := host M
  obtain ⟨_, hM, _, _, hdiff⟩ := host_bounds N hN
  have hcard : Ω.card = M := by simp [Ω, host]
  have hcap : (Ω.card : ℝ) ≤ 2 * N := by rw [hcard]; exact_mod_cast hM
  have hN' : (2 : ℝ) ^ 362 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have htail := (bernoulli_card_hoeffding (Ω := Ω) (B := Ω) Subset.rfl delta hN₀
    (by norm_num [eta] : 0 < eta / 2) hcap).2
  have hsmall : Real.exp (-((eta / 2) ^ 2) * N) < 1 / 4 := by
    rw [neg_mul]
    apply exp_neg_lt_quarter
    norm_num [eta]
    linarith only [hN']
  refine (measureReal_mono (μ := deletionLaw Ω delta) ?_ (measure_ne_top _ _)).trans_lt
    (htail.trans_lt hsmall)
  intro ω hω
  let D := deleted Ω ω
  have hD : D ⊆ Ω := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact v.prop
  change (Ω \ D).card < N at hω
  change (delta : ℝ) * Ω.card + (eta / 2) * N ≤ ((D ∩ Ω).card : ℝ)
  rw [inter_eq_left.mpr hD, hcard]
  refine hdiff.trans ?_
  have hh := card_sdiff_add_card_eq_card hD
  have hs : M ≤ D.card + N := by omega
  have hs' : (M : ℝ) ≤ (D.card : ℝ) + N := by exact_mod_cast hs
  linarith

/-- The eight proposed lemmas suffice at the exact stated threshold. -/
theorem visible_gap_428_of_inputs (inputs : Inputs) (N : ℕ) (hN : 2 ^ 362 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (427 / 428) * Real.sqrt N := by
  let Ω := host (host428 N)
  let μ := deletionLaw Ω delta
  let k := seedSize (host428 N) sigma
  let large : Set (Mask Ω) := {ω | containsSidon (Ω \ deleted Ω ω) k}
  let short : Set (Mask Ω) := {ω | (Ω \ deleted Ω ω).card < N}
  have hlarge : μ.real large < 1/4 := large_sidon_probability inputs N hN
  have hshort : μ.real short < 1/4 := short_probability N hN
  have hne : large ∪ short ≠ Set.univ := by
    intro he
    have hu := measureReal_union_le (μ := μ) large short
    rw [he, probReal_univ] at hu
    linarith only [hu, hlarge, hshort]
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hn : N ≤ (Ω \ deleted Ω ω).card := Nat.le_of_not_gt (fun h => hω (Or.inr h))
  have hbad : ¬ containsSidon (Ω \ deleted Ω ω) k := fun h => hω (Or.inl h)
  obtain ⟨_, hM, _, hc, _⟩ := host_bounds N hN
  obtain ⟨B, _, hB, h⟩ := trim_survivors sdiff_subset hn hM hbad hc.le
  exact ell_lt_of_host hB h

/-- Target for Main.lean after all eight inputs have proofs. -/
theorem visible_gap_428 :
    ∀ N : ℕ, 2 ^ 362 ≤ N → (Erdos530FC.ell N : ℝ) < (427 / 428) * Real.sqrt N :=
  visible_gap_428_of_inputs {
    pairs := fair_coin_pair
    count := @cut_collision_le
    missingBudget := @missing_energy_le
    duality := @tent_dual
    interpolation := @interpolate_grid
    convolution := grid_convolution
    certificate := row_certificate
    entropy := @entropy_and_error }

end

end ErdosSwarm.Erdos530Gap428
