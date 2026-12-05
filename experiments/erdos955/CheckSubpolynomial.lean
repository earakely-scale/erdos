import ErdosSwarm

/-! # Root-import checks for the subpolynomial case of Erdős problem 955 -/

namespace CheckSubpolynomial

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

open scoped Classical in
example (A : Set ℕ)
    (hA : ∀ e : ℝ, 0 < e → ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ e) :
    {n : ℕ | s n ∈ A}.HasDensity 0 :=
  preimage_hasDensity_zero_of_subpolynomial hA

open scoped Classical in
example (A : Set ℕ) (X T Y : ℕ) (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    (((range X).filter (fun n => 1 < s n ∧ s n < T ∧ s n ∈ A)).card : ℝ) / X ≤
      (Real.sqrt X)⁻¹ + 8 * (Real.log Y / Real.log X) + (Y : ℝ)⁻¹ +
        (Nat.count (· ∈ A) T : ℝ) / ((Y : ℝ) + 1) :=
  truncated_preimage_div_le A T hY hYX

-- At Y = 2, input 8 is smooth, 9 has a large prime square, and 10 has a large prime cofactor.
private def inputs (X T : ℕ) :=
  (range X).filter fun n => 1 < s n ∧ s n < T ∧ s n ∈ ({0, 1, 4, 7, 8} : Finset ℕ)

example : inputs 11 9 = {8, 9, 10} := by decide +kernel
example : inputs 10 9 = {8, 9} := by decide +kernel
example : inputs 11 8 = {8, 9} := by decide +kernel

#print axioms truncated_preimage_div_le
#print axioms preimage_hasDensity_zero_of_subpolynomial

end CheckSubpolynomial
