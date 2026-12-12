import FormalConjectures.ErdosProblems.«359»

/-!
# The first eight terms in Erdős problem 359

At each step the greedy sequence takes the least number above its last term that is missing
from the consecutive sums of the prefix. Every nonempty interval in that prefix has both
endpoints in the prefix. This lets Lean check all seven steps by finite enumeration.
-/

namespace ErdosSwarm.Erdos359

open _root_.Erdos359

/-- The proposed values at indices zero through seven, with default zero beyond the table. -/
def lowValue (i : ℕ) : ℕ := [1, 2, 4, 5, 8, 10, 14, 15].getD i 0

private abbrev Candidate (j m : ℕ) : Prop :=
  lowValue j < m ∧ ∀ a < j + 1, ∀ b < j + 1, m ≠ ∑ i ∈ Finset.Icc a b, lowValue i

private theorem candidates_eq {A : ℕ → ℕ} {j : ℕ} (h : ∀ i ≤ j, A i = lowValue i) :
    {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j → m ≠ ∑ i ∈ Finset.Icc a b, A i} =
      {m : ℕ | Candidate j m} := by
  have hsum (a b : ℕ) (hsub : Finset.Icc a b ⊆ Finset.Iic j) :
      (∑ i ∈ Finset.Icc a b, A i) = ∑ i ∈ Finset.Icc a b, lowValue i :=
    Finset.sum_congr rfl fun i hi => h i (Finset.mem_Iic.mp (hsub hi))
  ext m
  change (A j < m ∧ _) ↔ (lowValue j < m ∧ _)
  rw [h j le_rfl]
  refine and_congr_right fun hm => ⟨?_, ?_⟩
  · intro havoid a _ b hb
    have hsub : Finset.Icc a b ⊆ Finset.Iic j := fun i hi =>
      Finset.mem_Iic.mpr ((Finset.mem_Icc.mp hi).2.trans (Nat.le_of_lt_succ hb))
    rw [← hsum a b hsub]
    exact havoid a b hsub
  · intro havoid a b hsub
    rw [hsum a b hsub]
    by_cases hab : a ≤ b
    · have hb := Finset.mem_Iic.mp (hsub (Finset.right_mem_Icc.mpr hab))
      exact havoid a (by omega) b (by omega)
    · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab), Finset.sum_empty]
      exact ((Nat.zero_le _).trans_lt hm).ne'

private theorem table_steps : ∀ j < 7, Candidate j (lowValue (j + 1)) ∧
    ∀ m < lowValue (j + 1), ¬ Candidate j m := by
  decide

/-- Every greedy sequence starting at one agrees with the table through index seven. -/
theorem lowValues_eq {A : ℕ → ℕ} (hA : IsGoodFor A 1) (i : ℕ) (hi : i ≤ 7) :
    A i = lowValue i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact hA.1
    | succ j =>
      have hp (i : ℕ) (hi' : i ≤ j) : A i = lowValue i := ih i (by omega) (by omega)
      have hleast := hA.2.2 j
      rw [candidates_eq hp] at hleast
      obtain ⟨hnext, hminimal⟩ := table_steps j (by omega)
      exact le_antisymm (hleast.2 hnext) (le_of_not_gt fun hlt => hminimal _ hlt hleast.1)

/-- The image of the first eight indices, as stated in Formal Conjectures. -/
theorem isGoodFor_1_low_values : type_of% @_root_.Erdos359.erdos_359.variants.isGoodFor_1_low_values := by
  intro A hA
  have hindices : Set.Iic (7 : ℕ) = {0, 1, 2, 3, 4, 5, 6, 7} := by
    ext i
    simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  calc
    A '' (Set.Iic 7) = lowValue '' (Set.Iic 7) := Set.image_congr fun i hi => lowValues_eq hA i hi
    _ = _ := by
      rw [hindices]
      simp only [Set.image_insert_eq, Set.image_singleton]
      rfl

end ErdosSwarm.Erdos359
