import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Consecutive ratios in Erdős problem 1099

Summing the logarithms of successive ratios gives the difference of the endpoint
logarithms. For a positive nondecreasing sequence, the sum of the squared ratio
increments bounds the error in replacing each ratio `r` by `1 + log r`.

The divisors of two give a counterexample to the strict lower bound in the
docstring of `Erdos1099.erdos_1099.variants.ratio_sum` in Formal Conjectures.
-/

namespace ErdosSwarm.Erdos1099

open Finset

private theorem sum_one_add_log_ratio (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i) :
    ∑ i ∈ range m, (1 + Real.log (a (i + 1) / a i)) =
      m + Real.log (a m) - Real.log (a 0) := by
  calc
    _ = ∑ i ∈ range m, (1 + (Real.log (a (i + 1)) - Real.log (a i))) := by
      apply sum_congr rfl
      intro i hi
      have him := mem_range.mp hi
      rw [Real.log_div (ha _ him).ne' (ha _ him.le).ne']
    _ = _ := by
      rw [sum_add_distrib, sum_range_sub (fun i => Real.log (a i))]
      simp [add_sub_assoc]

/-- The sum of successive ratios exceeds or equals its telescoping logarithmic bound. -/
theorem le_sum_ratio (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i) :
    m + Real.log (a m) - Real.log (a 0) ≤ ∑ i ∈ range m, a (i + 1) / a i := by
  rw [← sum_one_add_log_ratio a m ha]
  apply sum_le_sum
  intro i hi
  have him := mem_range.mp hi
  have hr := div_pos (ha _ him) (ha _ him.le)
  linarith only [Real.log_le_sub_one_of_pos hr]

/-- For nondecreasing terms, squared ratio increments bound the error from above. -/
theorem sum_ratio_le (a : ℕ → ℝ) (m : ℕ) (ha : ∀ i ≤ m, 0 < a i)
    (hmono : ∀ i < m, a i ≤ a (i + 1)) :
    ∑ i ∈ range m, a (i + 1) / a i ≤ m + Real.log (a m) - Real.log (a 0) +
      ∑ i ∈ range m, (a (i + 1) / a i - 1) ^ 2 := by
  rw [← sum_one_add_log_ratio a m ha, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have him := mem_range.mp hi
  let r := a (i + 1) / a i
  have hr : 1 ≤ r := (one_le_div (ha i him.le)).mpr (hmono i him)
  have hr₀ := zero_lt_one.trans_le hr
  calc
    r = 1 + (1 - r⁻¹) + (r - 1) ^ 2 / r := by
      field_simp [hr₀.ne']
      ring
    _ ≤ _ := add_le_add (add_le_add_right (Real.one_sub_inv_le_log_of_pos hr₀) 1)
      (div_le_self (sq_nonneg _) hr)

/-- At two, the divisor-ratio sum is two and is strictly below the proposed bound. -/
theorem ratio_sum_two_lt :
    ∑ i : Fin ((2 : ℕ).divisors.card - 1),
      ((Nat.nth (· ∣ 2) (i + 1) : ℝ) / Nat.nth (· ∣ 2) i) <
        (2 : ℕ).divisors.card + Real.log 2 := by
  have h₀ : Nat.nth (· ∣ 2) 0 = 1 := Nat.nth_count (p := (· ∣ 2)) (n := 1) (by decide)
  have h₁ : Nat.nth (· ∣ 2) 1 = 2 := Nat.nth_count (p := (· ∣ 2)) (n := 2) (by decide)
  change (∑ i : Fin 1, ((Nat.nth (· ∣ 2) (i + 1) : ℝ) / Nat.nth (· ∣ 2) i)) <
    2 + Real.log 2
  rw [Fin.sum_univ_one]
  change (Nat.nth (· ∣ 2) 1 : ℝ) / Nat.nth (· ∣ 2) 0 < 2 + Real.log 2
  rw [h₁, h₀]
  simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)

end ErdosSwarm.Erdos1099
