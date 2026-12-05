import ErdosSwarm

/-! Root-import checks for the exceptional input bounds in Erdős problem 955. -/

namespace CheckSmoothNumbers

open Finset ErdosSwarm.Erdos955

example {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    ((Nat.smoothNumbersUpTo X (Y + 1)).card : ℝ) ≤
      Real.sqrt X + 8 * X * Real.log Y / Real.log X :=
  card_smoothNumbersUpTo_le_sqrt_add_log hY hYX

open scoped Classical in
example {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    (((Ioc 0 X).filter fun n => ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ^ 2 ∣ n).card : ℝ) ≤
      (X : ℝ) / Y :=
  card_filter_exists_large_prime_sq_dvd_le (by omega) hYX

example : Nat.smoothNumbersUpTo 9 (2 + 1) = {1, 2, 4, 8} := by decide +kernel
example : Nat.smoothNumbersUpTo 9 (3 + 1) = {1, 2, 3, 4, 6, 8, 9} := by decide +kernel
example : largePrimeSquareInputs 9 2 = {9} := by decide +kernel
example : largePrimeSquareInputs 9 3 = ∅ := by decide +kernel
example : largePrimeSquareInputs 8 2 = ∅ := by decide +kernel

-- Two different large prime squares dividing the same positive integer count it once.
example : (largePrimeSquareInputs 36 1).card = 13 := by decide +kernel

#print axioms card_smoothNumbersUpTo_le_sqrt_add_log
#print axioms mem_largePrimeSquareInputs
#print axioms card_largePrimeSquareInputs_le
#print axioms card_filter_exists_large_prime_sq_dvd_le

end CheckSmoothNumbers
