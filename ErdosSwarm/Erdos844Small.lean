import FormalConjectures.ErdosProblems.«844»

/-!
# Erdős Problem 844 for `N ≤ 10`, and attainment for every `N`

Formal Conjectures' `Erdos844.erdos_844` (FC `844.lean`, line 62) says that for every `N` the
largest `A ⊆ [1, N]` in which every product `a * b` (`a = b` included) is not squarefree has
size `(evenOrOddNonSquarefree N).card` (FC `844.lean`, line 37): the even numbers together with
the odd non-squarefree numbers. This file proves it for `N ≤ 10` only, so it is a
**partial result** of `erdos_844` and has no `Results` entry.

* Attainment (every `N`): `evenOrOddNonSquarefree N` itself works. A product of two even numbers
  is divisible by `2 * 2`; otherwise one factor is not squarefree, and neither is the product
  (`Squarefree.of_mul_left` / `Squarefree.of_mul_right`).
* Optimality (`N ≤ 10`): every admissible `A` lies in `(Finset.Icc 1 N).powerset`. After
  `interval_cases N`, `decide +kernel` checks all of these subsets. The cap is kept at 10: at
  `N = 12` the kernel got stuck reducing `Nat.minSqFac`.
-/

open Erdos844

namespace ErdosSwarm.Erdos844

/-- Every product of two elements of `evenOrOddNonSquarefree N` is not squarefree. -/
theorem not_squarefree_mul_of_mem {N a b : ℕ} (ha : a ∈ evenOrOddNonSquarefree N)
    (hb : b ∈ evenOrOddNonSquarefree N) : ¬ Squarefree (a * b) := by
  simp only [evenOrOddNonSquarefree, Finset.mem_filter] at ha hb
  intro hab
  rcases ha.2 with h2a | hsa
  · rcases hb.2 with h2b | hsb
    · have h4 : 2 * 2 ∣ a * b := mul_dvd_mul h2a h2b
      exact absurd (hab 2 h4) (by decide)
    · exact hsb hab.of_mul_right
  · exact hsa hab.of_mul_left

/-- The FC value is attained for every `N`, by `evenOrOddNonSquarefree N` itself. -/
theorem evenOrOddNonSquarefree_card_mem (N : ℕ) :
    (evenOrOddNonSquarefree N).card ∈ {k : ℕ | ∃ A ⊆ Finset.Icc 1 N,
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) ∧ A.card = k} :=
  ⟨evenOrOddNonSquarefree N, Finset.filter_subset _ _,
    fun _ ha _ hb => not_squarefree_mul_of_mem ha hb, rfl⟩

/-- For `N ≤ 10`, no admissible `A ⊆ [1, N]` is larger than `evenOrOddNonSquarefree N`. -/
theorem card_le_of_le_ten {N : ℕ} (hN : N ≤ 10) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hsq : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) :
    A.card ≤ (evenOrOddNonSquarefree N).card := by
  rw [← Finset.mem_powerset] at hA
  revert A
  interval_cases N <;> decide +kernel

/-- `erdos_844` for `N ≤ 10`. -/
theorem isGreatest_of_le_ten {N : ℕ} (hN : N ≤ 10) :
    IsGreatest {k : ℕ | ∃ A ⊆ Finset.Icc 1 N,
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b)) ∧ A.card = k}
      (evenOrOddNonSquarefree N).card := by
  refine ⟨evenOrOddNonSquarefree_card_mem N, ?_⟩
  rintro k ⟨A, hA, hsq, rfl⟩
  exact card_le_of_le_ten hN hA hsq

end ErdosSwarm.Erdos844
