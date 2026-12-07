import ErdosSwarm

/-! Checks for the Tutte–Berge separator used in rank two of Erdős #20. -/

namespace CheckPairSeparator

open Finset ErdosSwarm.Erdos20

example {α : Type*} [DecidableEq α] (T : Finset (Finset α)) (m : ℕ)
    (hT : ∀ e ∈ T, e.card = 2)
    (hm : ∀ I ⊆ T, (I : Set (Finset α)).PairwiseDisjoint id → I.card ≤ m) :
    ∃ (U : Finset α) (P : Finset (Finset α)),
      U.card + (∑ B ∈ P, B.card / 2) ≤ m ∧
      ∀ e ∈ T, Disjoint e U → ∃ B ∈ P, e ⊆ B :=
  exists_pair_separator T m hT hm

example {α : Type*} [DecidableEq α] :
    ∃ (U : Finset α) (P : Finset (Finset α)),
      U.card + (∑ B ∈ P, B.card / 2) ≤ 0 ∧
      ∀ e ∈ (∅ : Finset (Finset α)), Disjoint e U → ∃ B ∈ P, e ⊆ B := by
  apply exists_pair_separator
  · simp
  · intro I hI _
    simp [subset_empty.mp hI]

/-- Any three disjoint edges would be a three-petal sunflower with empty kernel. -/
example : ∃ (U : Finset (Fin 6)) (P : Finset (Finset (Fin 6))),
    U.card + (∑ B ∈ P, B.card / 2) ≤ 2 ∧
    ∀ e ∈ twoTriangles, Disjoint e U → ∃ B ∈ P, e ⊆ B := by
  apply exists_pair_separator _ _ twoTriangles_uniform
  intro I hI hd
  by_contra! h
  obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq (show 3 ≤ I.card from h)
  exact twoTriangles_no_sunflower ⟨J, hJ.trans hI, hcard, ∅,
    fun _ he _ hf hne => disjoint_iff_inter_eq_empty.mp (hd (hJ he) (hJ hf) hne)⟩

/-- A four-edge star on five points has matching number one. -/
private def star : Finset (Finset ℕ) := {{0, 1}, {0, 2}, {0, 3}, {0, 4}}

example : ∃ (U : Finset ℕ) (P : Finset (Finset ℕ)),
    U.card + (∑ B ∈ P, B.card / 2) ≤ 1 ∧
    ∀ e ∈ star, Disjoint e U → ∃ B ∈ P, e ⊆ B := by
  apply exists_pair_separator
  · decide
  · intro I hI hd
    have hzero : ∀ e ∈ star, 0 ∈ e := by decide
    refine card_le_one.mpr fun e he f hf => ?_
    by_contra hne
    exact disjoint_left.mp (hd he hf hne) (hzero e (hI he)) (hzero f (hI hf))

#print axioms ErdosSwarm.Erdos20.exists_pair_separator

end CheckPairSeparator
