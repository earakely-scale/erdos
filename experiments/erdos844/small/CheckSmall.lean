import ErdosSwarm

/-! # Checking the `N ≤ 10` case of Erdős Problem 844

`ErdosSwarm.Erdos844Small` proves FC's `erdos_844` (FC `844.lean`, line 62) for `N ≤ 10` only,
plus attainment of the FC value for every `N`: a partial result. This fixture restates the three
module theorems, restates FC's body under `N ≤ 10`, derives the `N = 10` instance (maximum `6`)
and pins the axioms. -/

open Erdos844

namespace ErdosSwarm.Erdos844

/- ## The three module theorems, restated -/

example (N : ℕ) :
    (evenOrOddNonSquarefree N).card ∈ {k : ℕ | ∃ A ⊆ Finset.Icc 1 N,
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) ∧ A.card = k} :=
  evenOrOddNonSquarefree_card_mem N

example {N : ℕ} (hN : N ≤ 10) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hsq : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) :
    A.card ≤ (evenOrOddNonSquarefree N).card :=
  card_le_of_le_ten hN hA hsq

example {N : ℕ} (hN : N ≤ 10) :
    IsGreatest {k : ℕ | ∃ A ⊆ Finset.Icc 1 N,
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) ∧ A.card = k}
      (evenOrOddNonSquarefree N).card :=
  isGreatest_of_le_ten hN

/- ## FC's body, under `N ≤ 10` -/

/-- FC's `erdos_844` body, token for token, for every `N ≤ 10`. -/
example : ∀ N : ℕ, N ≤ 10 →
    IsGreatest {k : ℕ | ∃ A ⊆ Finset.Icc 1 N,
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) ∧ A.card = k}
      (evenOrOddNonSquarefree N).card :=
  fun _ hN => isGreatest_of_le_ten hN

/- ## The instance `N = 10` -/

/-- `evenOrOddNonSquarefree 10 = {2, 4, 6, 8, 9, 10}` has 6 elements. -/
example : (evenOrOddNonSquarefree 10).card = 6 := by decide +kernel

/-- For `N = 10`, the largest admissible `A ⊆ [1, 10]` has 6 elements. -/
example : IsGreatest {k : ℕ | ∃ A ⊆ Finset.Icc 1 10,
    (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) ∧ A.card = k} 6 := by
  have h6 : (evenOrOddNonSquarefree 10).card = 6 := by decide +kernel
  rw [← h6]
  exact isGreatest_of_le_ten le_rfl

end ErdosSwarm.Erdos844

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos844.isGreatest_of_le_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos844.isGreatest_of_le_ten
