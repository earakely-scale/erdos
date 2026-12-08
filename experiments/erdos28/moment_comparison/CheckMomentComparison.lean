import ErdosSwarm

/-! # Finite moment comparisons for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset
open scoped Classical Pointwise

example (A : Set ℕ) (X : ℕ) :
    ((range X).filter (fun s => Odd (sumRep A s))).card ^ 2 ≤
      ∑ s ∈ range X, sumRep A s :=
  sq_card_odd_sumRep_le_sum A X

example (A : Set ℕ) (X k : ℕ) (hk : 3 ≤ k) :
    8 * 2 ^ k * X + (4 ^ k - 2 ^ k) * representationExcessMass A X ≤
      8 * (∑ s ∈ range X, sumRep A s ^ k) +
        8 * 2 ^ k * ((range X).filter (· ∉ A + A)).card +
        8 * 4 ^ k * ((range X).filter (fun s => Odd (sumRep A s))).card :=
  power_moment_comparison A X k hk

example (A : Set ℕ) (X : ℕ) :
    4 * X + representationExcessMass A X ≤ (∑ s ∈ range X, sumRep A s ^ 2) +
      4 * ((range X).filter (· ∉ A + A)).card +
      3 * ((range X).filter (fun s => Odd (sumRep A s))).card :=
  square_moment_comparison A X

example {r k : ℕ} (hk : 3 ≤ k) (hr : 4 ≤ r) :
    8 * 2 ^ k + (4 ^ k - 2 ^ k) * r * (r - 2) ≤ 8 * r ^ k :=
  power_moment_comparison_of_four_le hk hr

example (k : ℕ) : 8 * 2 ^ k + (4 ^ k - 2 ^ k) * 4 * (4 - 2) = 8 * (4 : ℕ) ^ k := by
  have h : (2 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
  omega

example (A : Set ℕ) (k : ℕ) :
    ((range 0).filter (fun s => Odd (sumRep A s))).card = 0 ∧
    ((range 0).filter (· ∉ A + A)).card = 0 ∧ representationExcessMass A 0 = 0 ∧
    (∑ s ∈ range 0, sumRep A s ^ k) = 0 := by
  simp [representationExcessMass]

private def four : Finset ℕ := {0, 1, 2, 3}

-- The first eight counts are 1, 2, 3, 4, 3, 2, 1, 0.
example : sumRep (four : Set ℕ) 7 = 0 ∧ sumRep (four : Set ℕ) 0 = 1 ∧
    sumRep (four : Set ℕ) 1 = 2 ∧ sumRep (four : Set ℕ) 2 = 3 ∧
    sumRep (four : Set ℕ) 3 = 4 := by
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

-- All pairs of the four midpoints contribute below the cutoff, giving equality.
example : ((range 8).filter (fun s => Odd (sumRep (four : Set ℕ) s))).card = 4 ∧
    ((range 8).filter (· ∉ (four : Set ℕ) + four)).card = 1 ∧
    (∑ s ∈ range 8, sumRep (four : Set ℕ) s) = 16 ∧
    representationExcessMass (four : Set ℕ) 8 = 14 ∧
    (∑ s ∈ range 8, sumRep (four : Set ℕ) s ^ 3) = 136 := by
  unfold representationExcessMass
  simp_rw [← sumRep_eq_zero_iff_not_mem_add, sumRep_eq_twice_strictSumCount]
  decide

#print axioms sq_card_odd_sumRep_le_sum
#print axioms power_moment_comparison_of_four_le
#print axioms sumRep_eq_zero_iff_not_mem_add
#print axioms power_moment_comparison
#print axioms square_moment_comparison
