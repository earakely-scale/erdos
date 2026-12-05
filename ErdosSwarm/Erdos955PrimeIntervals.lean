import ErdosSwarm.Erdos69PrimeHarmonic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Prime sums for the divisor window in Erdős problem 955

The exponential moment for the count of prime divisors uses a reciprocal sum between
two cutoffs. Counting the two marked primes in the divisor-window argument also requires
a bound in terms of the width of a real interval (equation (9) of the divisor-window note).
Both follow from Chebyshev's eventual upper bound with coefficient `7/5`.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open scoped Nat.Prime

theorem log_four_lt_seven_fifths : Real.log 4 < 7 / 5 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

private theorem logLog_interval_le {U V : ℝ} (hU : 1 < U) (hUV : U ≤ V) :
    Real.log (Real.log V) - Real.log (Real.log U) + 1 / Real.log V ≤
      (1 + Real.log (V / U)) / Real.log U := by
  have hlogU := Real.log_pos hU
  have hlogV := Real.log_pos (hU.trans_le hUV)
  have hD := Real.log_le_sub_one_of_pos (div_pos hlogV hlogU)
  rw [Real.log_div hlogV.ne' hlogU.ne'] at hD
  calc
    _ ≤ Real.log V / Real.log U - 1 + 1 / Real.log U :=
      add_le_add hD (one_div_le_one_div_of_le hlogU (Real.log_le_log (zero_lt_one.trans hU) hUV))
    _ = _ := by
      rw [Real.log_div ((zero_lt_one.trans hU).trans_le hUV).ne' (zero_lt_one.trans hU).ne']
      field_simp
      ring

/-- A single threshold gives the prime count and both bounds for the reciprocal sum
over the half-open interval `(U,V]`. -/
theorem exists_primeReciprocal_interval_bounds :
    ∃ A : ℝ, 1 < A ∧
      (∀ V : ℝ, A ≤ V → (π ⌊V⌋₊ : ℝ) ≤ (7 / 5) * V / Real.log V) ∧
      ∀ U V : ℝ, A ≤ U → U ≤ V →
        let H := ∑ p ∈ (Ioc ⌊U⌋₊ ⌊V⌋₊).filter Nat.Prime, (p : ℝ)⁻¹
        H ≤ (7 / 5) * (Real.log (Real.log V) - Real.log (Real.log U) + 1 / Real.log V) ∧
        H ≤ (7 / 5) * (1 + Real.log (V / U)) / Real.log U := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (sub_pos.mpr log_four_lt_seven_fifths))
  rw [show Real.log 4 + (7 / 5 - Real.log 4) = 7 / 5 by ring] at hB
  have hA : 1 < max 2 B := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  refine ⟨max 2 B, hA, fun V hV ↦ hB V ((le_max_right _ _).trans hV), ?_⟩
  intro U V hU hUV
  have hU1 := hA.trans_le hU
  have hrec := (Erdos69.primeReciprocal_bounds_of_primeCounting (c := 0) hU1 hUV
    (fun x hx ↦ ⟨by simp, hB x (((le_max_right _ _).trans hU).trans hx.1)⟩)).2
  have hwide : _ ≤ (7 / 5) * (Real.log (Real.log V) - Real.log (Real.log U) + 1 / Real.log V) :=
    hrec.trans_eq (by rw [mul_add, ← mul_div_assoc, mul_one])
  refine ⟨hwide, hwide.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (logLog_interval_le hU1 hUV) (by norm_num)

/-- At `z = 101/100` the moment bound with coefficient `7/5` has a positive exponent saving. -/
theorem primeDivisorCount_log_saving :
    (1 / 37875 : ℝ) ≤ (17 / 12) * Real.log (101 / 100) - (7 / 5) * (101 / 100 - 1) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
  norm_num at h ⊢
  linarith

end ErdosSwarm.Erdos955
