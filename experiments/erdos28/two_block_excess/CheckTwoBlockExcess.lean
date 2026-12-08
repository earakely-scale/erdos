import ErdosSwarm

/-! # Strict cutoffs in the two-block bounds for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

variable (A : Set ℕ)

example (m : ℕ) : (∑ s ∈ range (2 * m), sumRep A s) + prefixCount A m ^ 2 ≤
    2 * prefixCount A m * prefixCount A (2 * m) :=
  sum_sumRep_two_mul_add_prefix_sq_le A m

example (m : ℕ) : 2 * ((∑ s ∈ range (2 * m), sumRep A s : ℕ) : ℝ) ≤
    (Real.sqrt 3 - 1) * ((prefixCount A m : ℝ) ^ 2 + 2 * (prefixCount A (2 * m) : ℝ) ^ 2) :=
  two_mul_sum_sumRep_le_two_block_squares A m

example : 2 * ((∑ s ∈ range 0, sumRep A s : ℕ) : ℝ) ≤
    (Real.sqrt 3 - 1) * ((prefixCount A 0 : ℝ) ^ 2 + 2 * (prefixCount A 0 : ℝ) ^ 2) := by
  simpa only [Nat.mul_zero] using two_mul_sum_sumRep_le_two_block_squares A 0

private def crossBlock : Finset ℕ := {0, 1, 3}

-- At m = 3, (0,3) and (3,0) both count. The sum 3 + 3 is at the excluded endpoint.
example : prefixCount (crossBlock : Set ℕ) 3 = 2 ∧ prefixCount (crossBlock : Set ℕ) 6 = 3 ∧
    sumRep (crossBlock : Set ℕ) 3 = 2 ∧ sumRep (crossBlock : Set ℕ) 6 = 1 ∧
    (∑ s ∈ range 6, sumRep (crossBlock : Set ℕ) s) = 8 := by
  have h (n : ℕ) : prefixCount (crossBlock : Set ℕ) n = (crossBlock.filter (· < n)).card := by
    rw [prefixCount, ← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  rw [h, h]
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

example {b c : ℝ} (hmean : ∀ d : ℝ, d < b → ∀ᶠ X : ℕ in atTop,
    d ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X)
    (hc : c < (2 * b - 5 * (Real.sqrt 3 - 1)) / (3 * (Real.sqrt 3 - 1))) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_sumRep_mean A hmean hc

example (hA : (A + A)ᶜ.Finite) {c : ℝ} (hc : c < 2 * Real.sqrt 3 / 3 - 1) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_cofinite A hA hc

example (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, (3 / 20 : ℝ) ≤ (representationExcessMass A X : ℝ) / X := by
  apply eventually_le_excessMass_div_of_cofinite A hA
  have h : (69 / 40 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

#print axioms sum_sumRep_two_mul_add_prefix_sq_le
#print axioms two_mul_sum_sumRep_le_two_block_squares
#print axioms eventually_le_excessMass_div_of_sumRep_mean
#print axioms eventually_le_excessMass_div_of_cofinite
