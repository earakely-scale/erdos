import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reciprocal prime counts between two cutoffs

Abel summation and the Chebyshev bounds give two-sided bounds in terms of
the difference of iterated logarithms.
-/

namespace ErdosSwarm.Erdos69

open Filter Finset MeasureTheory
open scoped Nat.Prime Topology

private theorem eventually_primeCounting_bounds :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * x / Real.log x ≤ (π ⌊x⌋₊ : ℝ) ∧
      (π ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x := by
  refine ⟨Real.log 4 + 1, Real.log 2 / 2, by positivity, by positivity, ?_⟩
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (x + 2) / x) atTop (𝓝 0) := by
    have hshift : Tendsto (fun x : ℝ ↦ x + 2) atTop atTop := tendsto_atTop_add_const_right atTop 2 tendsto_id
    have hratio : Tendsto (fun x : ℝ ↦ (x + 2) / x) atTop (𝓝 1) := by
      have hf := (tendsto_inv_atTop_zero.const_mul (2 : ℝ)).const_add (1 : ℝ)
      have hf' : Tendsto (fun x : ℝ ↦ 1 + 2 * x⁻¹) atTop (𝓝 1) := by simpa using hf
      apply hf'.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp
    have h := ((show Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hshift).mul hratio
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp
    field_simp
  have hsmall := hlog.eventually (gt_mem_nhds (show 0 < Real.log 2 / 4 by positivity))
  filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (4 : ℝ), hsmall] with x hu hx hs
  refine ⟨?_, hu⟩
  have hx1 : 1 < x := by linarith
  apply le_trans _ (Chebyshev.pi_ge' hx1)
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg hx1.le)
  have hs' := (div_lt_iff₀ (show 0 < x by linarith)).mp hs
  nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

private theorem sum_indicator_prime (n : ℕ) :
    (∑ k ∈ Icc 0 n, if k.Prime then (1 : ℝ) else 0) = π n := by
  rw [← sum_filter]
  simp [Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range, ← Nat.range_succ_eq_Icc_zero]

private theorem primeReciprocal_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) =
      (π ⌊b⌋₊ : ℝ) / b - (π ⌊a⌋₊ : ℝ) / a +
        ∫ t in a..b, (π ⌊t⌋₊ : ℝ) / t ^ 2 := by
  have hax : ∀ t ∈ Set.Icc a b, 0 < t := fun _ ht ↦ ha.trans_le ht.1
  have hd (t : ℝ) (ht : t ≠ 0) : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(t ^ 2)⁻¹) t := by
    simpa [one_div] using hasDerivAt_inv ht
  have hf : IntegrableOn (deriv fun x : ℝ ↦ x⁻¹) (Set.Icc a b) := by
    refine (show ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc a b) from ?_).integrableOn_compact isCompact_Icc |>.congr_fun ?_ measurableSet_Icc
    · exact (continuous_pow 2).continuousOn.inv₀ (fun x hx ↦ pow_ne_zero _ (hax x hx).ne') |>.neg
    · exact fun t ht ↦ ((hd t (hax t ht).ne').deriv).symm
  have h := sum_mul_eq_sub_sub_integral_mul (fun k ↦ if k.Prime then (1 : ℝ) else 0)
    ha.le hab (fun t ht ↦ (hd t (hax t ht).ne').differentiableAt) hf
  simp only [sum_indicator_prime] at h
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
  rw [← intervalIntegral.integral_of_le hab] at h
  rw [h, div_eq_inv_mul, div_eq_inv_mul, sub_eq_add_neg]
  congr 1
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  dsimp only
  rw [(hd t (hax t ht).ne').deriv, neg_mul, neg_neg, div_eq_inv_mul]

/-- On a real interval, bounds for the prime counting function give bounds for the sum
of prime reciprocals, with the same coefficients. -/
theorem primeReciprocal_bounds_of_primeCounting {a b c C : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hπ : ∀ x ∈ Set.Icc a b, c * x / Real.log x ≤ (π ⌊x⌋₊ : ℝ) ∧
      (π ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x) :
    let H := ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹
    let D := Real.log (Real.log b) - Real.log (Real.log a)
    c * D - C / Real.log a ≤ H ∧ H ≤ C * D + C / Real.log b := by
  have hmem (x : ℝ) (hx : x ∈ Set.uIcc a b) : 1 < x :=
    ha.trans_le ((Set.uIcc_of_le hab ▸ hx).1)
  let g (x : ℝ) := (x * Real.log x)⁻¹
  have hg : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_id.continuousOn.mul (Real.continuousOn_log.mono
      (fun x hx ↦ (zero_lt_one.trans (hmem x hx)).ne'))).inv₀
      (fun x hx ↦ mul_ne_zero (zero_lt_one.trans (hmem x hx)).ne'
        (Real.log_pos (hmem x hx)).ne')
  have hI : (∫ x in a..b, g x) = Real.log (Real.log b) - Real.log (Real.log a) := by
    convert integral_inv_div_log ha (ha.trans_le hab) using 1
    apply intervalIntegral.integral_congr
    intro x _
    simp [g, div_eq_mul_inv, mul_comm]
  have hf : IntervalIntegrable (fun x : ℝ ↦ (π ⌊x⌋₊ : ℝ) / x ^ 2) volume a b := by
    apply IntervalIntegrable.mul_continuousOn
    · apply Monotone.intervalIntegrable
      exact fun x y hxy ↦ Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_le_floor hxy))
    · exact (continuous_pow 2).continuousOn.inv₀
        (fun x hx ↦ pow_ne_zero _ (zero_lt_one.trans (hmem x hx)).ne')
  have hcomp (x : ℝ) (hx : x ∈ Set.Icc a b) :
      c * g x ≤ (π ⌊x⌋₊ : ℝ) / x ^ 2 ∧ (π ⌊x⌋₊ : ℝ) / x ^ 2 ≤ C * g x := by
    have hx0 := zero_lt_one.trans (ha.trans_le hx.1)
    have hnorm (v : ℝ) : v * g x * x ^ 2 = v * x / Real.log x := by
      dsimp [g]
      field_simp
    rw [le_div_iff₀ (sq_pos_of_pos hx0), div_le_iff₀ (sq_pos_of_pos hx0), hnorm, hnorm]
    exact hπ x hx
  have hlow := intervalIntegral.integral_mono_on hab (hg.const_mul c) hf
    (fun x hx ↦ (hcomp x hx).1)
  have hupp := intervalIntegral.integral_mono_on hab hf (hg.const_mul C)
    (fun x hx ↦ (hcomp x hx).2)
  rw [intervalIntegral.integral_const_mul, hI] at hlow hupp
  have hend (x : ℝ) (hx : x ∈ Set.Icc a b) : (π ⌊x⌋₊ : ℝ) / x ≤ C / Real.log x := by
    apply (div_le_iff₀ (zero_lt_one.trans (ha.trans_le hx.1))).mpr
    simpa only [mul_div_right_comm] using (hπ x hx).2
  dsimp
  rw [primeReciprocal_eq (zero_lt_one.trans ha) hab]
  constructor <;> linarith [hend a ⟨le_rfl, hab⟩, hend b ⟨hab, le_rfl⟩,
    div_nonneg (Nat.cast_nonneg (π ⌊a⌋₊)) (zero_lt_one.trans ha).le,
    div_nonneg (Nat.cast_nonneg (π ⌊b⌋₊)) ((zero_lt_one.trans ha).le.trans hab)]

/-- The reciprocal mass between the two cutoffs is bounded by a difference of log logs. -/
theorem exists_primeReciprocal_bounds :
    ∃ A : ℕ, 1 < A ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ x : ℝ, A ≤ x → (π ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x) ∧
      ∀ a b : ℕ, A ≤ a → a ≤ b →
        let H := ∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹
        let D := Real.log (Real.log b) - Real.log (Real.log a)
        c * D - C / Real.log a ≤ H ∧ H ≤ C * D + C / Real.log b := by
  obtain ⟨C, c, hC, hc, h⟩ := eventually_primeCounting_bounds
  obtain ⟨B, hB⟩ := eventually_atTop.mp h
  let A := max 2 ⌈B⌉₊
  have hA : B ≤ (A : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hA1 : 1 < A := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _)
  refine ⟨A, hA1, C, c, hC, hc, fun x hx ↦ (hB x (hA.trans hx)).2, ?_⟩
  intro a b ha hab
  have haR : (1 : ℝ) < a := by exact_mod_cast hA1.trans_le ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  simpa only [Nat.floor_natCast] using primeReciprocal_bounds_of_primeCounting haR habR
    (fun x hx ↦ hB x ((hA.trans (Nat.cast_le.mpr ha)).trans hx.1))

end ErdosSwarm.Erdos69
