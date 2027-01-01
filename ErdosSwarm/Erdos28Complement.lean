import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Complementary representation counts for Erdős Problem 28

Each integer from 0 to `n` occurs once in each coordinate of the ordered pairs
summing to `n`. Counting the coordinates in `A` gives a finite identity between
the representation counts of `A` and its complement. It does not decide #28.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset

open scoped Classical in
/-- The size of the prefix of `A` determines the change in count under complementation. -/
theorem sumRep_compl_add (A : Set ℕ) (n : ℕ) :
    sumRep Aᶜ n + 2 * #{a ∈ range (n + 1) | a ∈ A} = sumRep A n + (n + 1) := by
  have first : (∑ p ∈ antidiagonal n, if p.1 ∈ A then 1 else 0) =
      #{a ∈ range (n + 1) | a ∈ A} := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, card_filter]
  have second : (∑ p ∈ antidiagonal n, if p.2 ∈ A then 1 else 0) =
      #{a ∈ range (n + 1) | a ∈ A} :=
    (Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun p => if p.1 ∈ A then 1 else 0)).trans first
  have total : (∑ _p ∈ antidiagonal n, 1) = n + 1 := by simp
  rw [two_mul, ← congrArg₂ (· + ·) first second, ← total,
    sumRep_def, sumRep_def, card_filter, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ A <;> simp [ha, hb]

open scoped Classical in
/-- The counts agree exactly when `A` occupies half of the prefix through `n`. -/
theorem sumRep_compl_eq_iff (A : Set ℕ) (n : ℕ) :
    sumRep Aᶜ n = sumRep A n ↔ 2 * #{a ∈ range (n + 1) | a ∈ A} = n + 1 := by
  have h := sumRep_compl_add A n
  omega

end ErdosSwarm.Erdos28
