import ErdosSwarm.Erdos28ExceptionalBlocks
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Logarithmic weight of small first-moment excess for Erdős problem 28

For a cofinite sumset and any `0 ≤ α < 1/2`, the cutoffs where the first
moment is at most `2X + C √X (log X)^α` have summable weight `1/(X log X)`.
Group four-adic blocks with exponents between `m` and `2m`. Each block
has weight at most `6/(m log 4)`, and the finite estimate
`card_low_firstMoment_blocks_le` bounds the number that contribute by a constant times
`m^(2α)`. Taking `m = 2^n` gives a convergent geometric series.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset Real
open scoped Classical Pointwise Topology

local notation "M(" A "," X ")" => (∑ s ∈ range X, sumRep A s : ℕ)

/-- Cutoffs of at least three where the signed first-moment excess is at most
`C √X (log X)^α`. -/
def LowFirstMomentCutoff (A : Set ℕ) (C α : ℝ) (X : ℕ) : Prop :=
  3 ≤ X ∧ (M(A,X) : ℝ) ≤ 2 * X + C * √(X : ℝ) * (log X) ^ α

private theorem fourAdicCutoff_mono : Monotone fourAdicCutoff := by
  intro i j hij
  have := Nat.pow_le_pow_right (by decide : 0 < 4) hij
  dsimp [fourAdicCutoff]
  omega

private noncomputable def logWeight (P : ℕ → Prop) (X : ℕ) : ℝ :=
  if P X then 1 / ((X : ℝ) * log X) else 0

private theorem logWeight_nonneg (P : ℕ → Prop) (X : ℕ) : 0 ≤ logWeight P X := by
  unfold logWeight
  split_ifs
  · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg X) (log_natCast_nonneg X))
  · rfl

private theorem sum_blocks (f : ℕ → ℝ) {e : ℕ → ℕ} (he : Monotone e) (n : ℕ) :
    ∑ X ∈ Ico (e 0) (e n), f X =
      ∑ j ∈ range n, ∑ X ∈ Ico (e j) (e (j + 1)), f X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, sum_Ico_consecutive _ (he n.zero_le) (he n.le_succ)]

private theorem summable_of_block_sums (f : ℕ → ℝ) (hf : ∀ X, 0 ≤ f X)
    {e : ℕ → ℕ} (he : Monotone e) (hdom : ∀ n, n ≤ e n)
    (hs : Summable fun j => ∑ X ∈ Ico (e j) (e (j + 1)), f X) : Summable f := by
  let g (j : ℕ) := ∑ X ∈ Ico (e j) (e (j + 1)), f X
  refine summable_of_sum_range_le (c := (∑ X ∈ range (e 0), f X) + ∑' j, g j) hf fun n => ?_
  calc
    ∑ X ∈ range n, f X ≤ ∑ X ∈ range (e n), f X :=
      sum_mono_set_of_nonneg hf (range_mono (hdom n))
    _ = (∑ X ∈ range (e 0), f X) + ∑ j ∈ range n, g j := by
      rw [← sum_range_add_sum_Ico f (he n.zero_le), sum_blocks f he]
    _ ≤ _ := add_le_add_right (hs.sum_le_tsum _ fun j _ => sum_nonneg fun X _ => hf X) _

-- Every block with index k ≥ m costs at most 6/(m log 4).
private theorem block_weight_le (P : ℕ → Prop) {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k) :
    ∑ X ∈ Ico (fourAdicCutoff k) (fourAdicCutoff (k + 1)), logWeight P X ≤ 6 / (m * log 4) := by
  have hlog : 0 < log 4 := log_pos (by norm_num)
  have hcard : (Ico (fourAdicCutoff k) (fourAdicCutoff (k + 1))).card = 6 * 4 ^ k := by
    rw [Nat.card_Ico]
    simp only [fourAdicCutoff, pow_succ]
    omega
  calc
    _ ≤ ∑ _X ∈ Ico (fourAdicCutoff k) (fourAdicCutoff (k + 1)),
        1 / ((4 : ℝ) ^ k * (m * log 4)) := by
      apply sum_le_sum
      intro X hX
      have hkX : 4 ^ k ≤ X := by
        have hx := (mem_Ico.mp hX).1
        dsimp only [fourAdicCutoff] at hx
        omega
      have hmX := (Nat.pow_le_pow_right (by decide : 0 < 4) hmk).trans hkX
      have hlogX : (m : ℝ) * log 4 ≤ log X := by
        rw [← log_pow]
        apply log_le_log (by positivity)
        exact_mod_cast hmX
      unfold logWeight
      split_ifs
      · apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul (by exact_mod_cast hkX) hlogX (by positivity) (Nat.cast_nonneg _)
      · positivity
    _ = _ := by
      rw [sum_const, hcard, nsmul_eq_mul]
      push_cast
      field_simp

private theorem log_le_nine_mul {m j X : ℕ} (hj : j < m) (hX : 0 < X)
    (hend : X < fourAdicCutoff (m + j + 1)) : log X ≤ 9 * m := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 4) (show m + j + 1 ≤ 2 * m by omega)
  have hXle : X ≤ 4 ^ (2 * m + 1) := by
    dsimp only [fourAdicCutoff] at hend
    rw [pow_succ]
    omega
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  calc
    log X ≤ log ((4 : ℝ) ^ (2 * m + 1)) :=
      log_le_log (by exact_mod_cast hX) (by exact_mod_cast hXle)
    _ = (2 * (m : ℝ) + 1) * log 4 := by rw [log_pow]; push_cast; rfl
    _ ≤ (2 * (m : ℝ) + 1) * 3 := by
      gcongr
      exact (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
    _ ≤ _ := by linarith

private theorem eventually_ceil_mul_rpow_le (D : ℝ) {α : ℝ} (hα : α < 1) :
    ∀ᶠ m : ℕ in atTop, ⌈D * (m : ℝ) ^ α⌉₊ ≤ m := by
  have h : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop D, eventually_gt_atTop 0] with m hD hm
  apply Nat.ceil_le.mpr
  calc
    _ ≤ (m : ℝ) ^ (1 - α) * (m : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right hD (rpow_nonneg (Nat.cast_nonneg m) _)
    _ = _ := by rw [← rpow_add (by positivity), sub_add_cancel, rpow_one]

private noncomputable def occupiedBlocks (P : ℕ → Prop) (m : ℕ) : Finset ℕ :=
  (range m).filter fun j => ∃ X ∈ Ico (fourAdicCutoff (m + j)) (fourAdicCutoff (m + j + 1)), P X

private theorem window_weight_le (P : ℕ → Prop) {m : ℕ} (hm : 0 < m) :
    ∑ X ∈ Ico (fourAdicCutoff m) (fourAdicCutoff (2 * m)), logWeight P X ≤
      ((occupiedBlocks P m).card : ℝ) * (6 / (m * log 4)) := by
  let g (j : ℕ) := ∑ X ∈ Ico (fourAdicCutoff (m + j)) (fourAdicCutoff (m + j + 1)), logWeight P X
  calc
    _ = ∑ j ∈ range m, g j := by
      simpa only [g, Nat.add_zero, two_mul, Nat.add_assoc] using
        sum_blocks (logWeight P) (e := fun j => fourAdicCutoff (m + j))
          (fourAdicCutoff_mono.comp (monotone_const.add monotone_id)) m
    _ = ∑ j ∈ occupiedBlocks P m, g j := by
      apply (sum_subset (s₁ := occupiedBlocks P m) ?_ ?_).symm
      · intro j hj
        simp only [occupiedBlocks, mem_filter] at hj
        exact hj.1
      · intro j hj hnot
        apply sum_eq_zero
        intro X hX
        apply if_neg
        intro hp
        apply hnot
        simp only [occupiedBlocks, mem_filter]
        exact ⟨hj, X, hX, hp⟩
    _ ≤ ∑ _j ∈ occupiedBlocks P m, 6 / ((m : ℝ) * log 4) :=
      sum_le_sum fun j _ => block_weight_le P hm (Nat.le_add_right m j)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

-- Round up one common coefficient for the whole window before counting its blocks.
private theorem window_weight_le_of_count (A : Set ℕ) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    {m K : ℕ} (hm : 0 < m) (hK : C * 9 ^ α * (m : ℝ) ^ α ≤ K)
    (hcount : ((range (m + 1)).filter fun j => ∃ X ∈
        Ico (fourAdicCutoff (m + j)) (fourAdicCutoff (m + j + 1)),
        (M(A,X) : ℝ) ≤ 2 * X + K * √(X : ℝ)).card ≤ 112 * (3 * K + 7) ^ 2) :
    ∑ X ∈ Ico (fourAdicCutoff m) (fourAdicCutoff (2 * m)), logWeight (LowFirstMomentCutoff A C α) X ≤
      112 * (3 * (K : ℝ) + 7) ^ 2 * (6 / (m * log 4)) := by
  have hsize : (occupiedBlocks (LowFirstMomentCutoff A C α) m).card ≤ 112 * (3 * K + 7) ^ 2 := by
    refine (card_le_card ?_).trans hcount
    intro j hj
    simp only [occupiedBlocks, mem_filter, mem_range] at hj
    obtain ⟨hjm, X, hX, h3, hM⟩ := hj
    simp only [mem_filter, mem_range]
    refine ⟨by omega, X, hX, hM.trans ?_⟩
    have hlog := log_le_nine_mul hjm (by omega : 0 < X) (mem_Ico.mp hX).2
    have hcoef : C * (log X) ^ α ≤ K := calc
      _ ≤ C * (9 * (m : ℝ)) ^ α := mul_le_mul_of_nonneg_left
        (rpow_le_rpow (log_natCast_nonneg X) hlog hα) hC
      _ = C * 9 ^ α * (m : ℝ) ^ α := by rw [mul_rpow (by norm_num) (Nat.cast_nonneg m)]; ring
      _ ≤ _ := hK
    linarith only [mul_le_mul_of_nonneg_right hcoef (sqrt_nonneg (X : ℝ))]
  apply (window_weight_le (LowFirstMomentCutoff A C α) hm).trans
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hsize)
  exact div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg m) (log_nonneg (by norm_num)))

private theorem eventually_window_bound (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {C α : ℝ} (hC : 0 < C) (hα : 0 ≤ α) (hhalf : α < 1 / 2) :
    ∃ L : ℝ, ∀ᶠ m : ℕ in atTop,
      ∑ X ∈ Ico (fourAdicCutoff m) (fourAdicCutoff (2 * m)), logWeight (LowFirstMomentCutoff A C α) X ≤
        L * (m : ℝ) ^ (2 * α - 1) := by
  let D := C * 9 ^ α
  have hD : 0 ≤ D := mul_nonneg hC.le (rpow_nonneg (by norm_num) _)
  refine ⟨112 * (3 * D + 10) ^ 2 * (6 / log 4), ?_⟩
  filter_upwards [eventually_ceil_mul_rpow_le D (show α < 1 by linarith),
    eventually_ge_atTop 4, eventually_ge_atTop (A + A)ᶜ.ncard] with m hKm h4 hH
  let K := ⌈D * (m : ℝ) ^ α⌉₊
  have hm : 0 < m := by omega
  have hpow : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hcount := card_low_firstMoment_blocks_le A hA K m (h4.trans hpow) (hKm.trans hpow) (hH.trans hpow)
  have hq : 3 * (K : ℝ) + 7 ≤ (3 * D + 10) * (m : ℝ) ^ α := by
    have hceil : (K : ℝ) < D * (m : ℝ) ^ α + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hD (rpow_nonneg (Nat.cast_nonneg m) α))
    have hone : 1 ≤ (m : ℝ) ^ α := one_le_rpow (by exact_mod_cast hm) hα
    linarith
  calc
    _ ≤ 112 * (3 * (K : ℝ) + 7) ^ 2 * (6 / (m * log 4)) :=
      window_weight_le_of_count A hC.le hα hm (Nat.le_ceil (D * (m : ℝ) ^ α)) hcount
    _ ≤ 112 * ((3 * D + 10) * (m : ℝ) ^ α) ^ 2 * (6 / (m * log 4)) := by
      gcongr
    _ = _ := by
      rw [rpow_sub (by exact_mod_cast hm) (2 * α) 1, rpow_one,
        mul_comm 2 α, rpow_mul (Nat.cast_nonneg m) α 2, rpow_two]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The low first-moment cutoffs have summable weight `1/(X log X)` for every
subcritical logarithmic exponent. -/
theorem summable_lowFirstMomentCutoff (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {C α : ℝ} (hC : 0 < C) (hα : 0 ≤ α) (hhalf : α < 1 / 2) :
    Summable fun X : ℕ => if LowFirstMomentCutoff A C α X then 1 / ((X : ℝ) * log X) else 0 := by
  let e (n : ℕ) := fourAdicCutoff (2 ^ n)
  have he : Monotone e := fourAdicCutoff_mono.comp fun _ _ h => Nat.pow_le_pow_right (by decide) h
  have hdom (n : ℕ) : n ≤ e n := by
    have h₂ : n < 2 ^ n := Nat.lt_two_pow_self
    have h₄ : 2 ^ n < 4 ^ (2 ^ n) := Nat.lt_pow_self (by decide)
    dsimp only [e, fourAdicCutoff]
    omega
  let P := LowFirstMomentCutoff A C α
  apply summable_of_block_sums (logWeight P) (logWeight_nonneg P) he hdom
  obtain ⟨L, hwindow⟩ := eventually_window_bound A hA hC hα hhalf
  have hgeo := summable_geometric_of_lt_one (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * α - 1))
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  apply (hgeo.mul_left L).of_norm_bounded_eventually_nat
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
  filter_upwards [hpow.eventually hwindow] with n hn
  rw [Real.norm_of_nonneg (sum_nonneg fun X _ => logWeight_nonneg P X),
    rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [e, P, pow_succ (2 : ℕ) n, Nat.mul_comm (2 ^ n) 2, Nat.cast_pow, Nat.cast_ofNat]
    using hn

-- For fixed X its normalized harmonic contribution tends to zero. For X ≤ Y
-- the logarithmic weight dominates that contribution, so Tannery's theorem applies.
private theorem density_zero_of_summable_logWeight {P : ℕ → Prop} (hP : ∀ X, P X → 3 ≤ X)
    (hs : Summable (logWeight P)) :
    Tendsto (fun Y : ℕ => (∑ X ∈ (range (Y + 1)).filter P, 1 / (X : ℝ)) / log Y)
      atTop (𝓝 0) := by
  let f (Y X : ℕ) : ℝ := if X ≤ Y ∧ P X then (1 / (X : ℝ)) / log Y else 0
  have hlog : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpoint (X : ℕ) : Tendsto (fun Y => f Y X) atTop (𝓝 0) := by
    by_cases hp : P X
    · apply (hlog.const_div_atTop (1 / (X : ℝ))).congr'
      filter_upwards [eventually_ge_atTop X] with Y hY
      simp [f, hY, hp]
    · simp [f, hp]
  have hbound : ∀ᶠ Y : ℕ in atTop, ∀ X, ‖f Y X‖ ≤ logWeight P X := by
    apply Eventually.of_forall
    intro Y X
    by_cases hx : X ≤ Y ∧ P X
    · have hX : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by have := hP X hx.2; omega)
      have hXY : log X ≤ log Y := log_le_log (by linarith) (by exact_mod_cast hx.1)
      have hpos : 0 < log X := log_pos hX
      rw [show f Y X = (1 / (X : ℝ)) / log Y by simp [f, hx], Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by positivity) (hpos.le.trans hXY))]
      simp only [logWeight, if_pos hx.2, ← div_div]
      exact div_le_div_of_nonneg_left (by positivity) hpos hXY
    · simpa [f, hx] using logWeight_nonneg P X
  have ht := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ)) hs hpoint hbound
  simp only [tsum_zero] at ht
  apply ht.congr
  intro Y
  rw [tsum_eq_sum (s := (range (Y + 1)).filter P), sum_div]
  · apply sum_congr rfl
    intro X hX
    obtain ⟨hY, hp⟩ := mem_filter.mp hX
    exact if_pos ⟨Nat.le_of_lt_succ (mem_range.mp hY), hp⟩
  · intro X hX
    apply if_neg
    rintro ⟨hXY, hp⟩
    exact hX (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hXY), hp⟩)

/-- The harmonic weight of low cutoffs through `Y`, divided by `log Y`, tends to zero. -/
theorem tendsto_lowFirstMomentCutoff_logDensity (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {C α : ℝ} (hC : 0 < C) (hα : 0 ≤ α) (hhalf : α < 1 / 2) :
    Tendsto (fun Y : ℕ => (∑ X ∈ (range (Y + 1)).filter (LowFirstMomentCutoff A C α),
      1 / (X : ℝ)) / log Y) atTop (𝓝 0) :=
  density_zero_of_summable_logWeight (fun _ h => h.1) (summable_lowFirstMomentCutoff A hA hC hα hhalf)

/-- Both weight conclusions at the fixed square-root threshold. -/
theorem lowFirstMomentCutoff_sqrt (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {C : ℝ} (hC : 0 < C) :
    let P := fun X : ℕ => 3 ≤ X ∧ (M(A,X) : ℝ) ≤ 2 * X + C * √(X : ℝ)
    (Summable fun X : ℕ => if P X then 1 / ((X : ℝ) * log X) else 0) ∧
      Tendsto (fun Y : ℕ => (∑ X ∈ (range (Y + 1)).filter P, 1 / (X : ℝ)) / log Y) atTop (𝓝 0) := by
  simpa only [sum_filter, LowFirstMomentCutoff, rpow_zero, mul_one] using
    And.intro (summable_lowFirstMomentCutoff A hA hC (α := 0) le_rfl (by norm_num))
      (tendsto_lowFirstMomentCutoff_logDensity A hA hC (α := 0) le_rfl (by norm_num))

/-- Both weight conclusions at logarithmic exponent one quarter. -/
theorem lowFirstMomentCutoff_log_quarter (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {C : ℝ} (hC : 0 < C) :
    let P := LowFirstMomentCutoff A C (1 / 4)
    (Summable fun X : ℕ => if P X then 1 / ((X : ℝ) * log X) else 0) ∧
      Tendsto (fun Y : ℕ => (∑ X ∈ (range (Y + 1)).filter P, 1 / (X : ℝ)) / log Y) atTop (𝓝 0) :=
  ⟨summable_lowFirstMomentCutoff A hA hC (by norm_num) (by norm_num),
    tendsto_lowFirstMomentCutoff_logDensity A hA hC (by norm_num) (by norm_num)⟩

end ErdosSwarm.Erdos28
