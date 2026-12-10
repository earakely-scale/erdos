import FormalConjectures.ErdosProblems.«1179»

/-! # The subset-sum lower bound for Erdős problem 1179

A balanced set with tolerance below one represents every group element as a subset sum.
Counting the subsets gives the lower bound in Formal Conjectures.
-/

open _root_.Erdos1179

namespace ErdosSwarm.Erdos1179

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Every group element has a representation when the relative error is less than one. -/
theorem repCount_pos {ε : ℝ} {A : Finset G} (hε : ε < 1) (hA : IsBalanced ε A) (g : G) :
    0 < repCount A g := by
  let mean : ℝ := 2 ^ A.card / Fintype.card G
  have hmean : 0 < mean := by
    dsimp [mean]
    positivity
  apply Nat.pos_of_ne_zero
  intro hzero
  have h : |(repCount A g : ℝ) - mean| ≤ ε * mean := hA g
  have hle : mean ≤ ε * mean := by simpa [hzero, abs_of_pos hmean] using h
  exact (mul_lt_of_lt_one_left hmean hε).not_ge hle

/-- The subset-sum map sends the powerset of a balanced set onto the group. -/
theorem lower_bound : type_of% @_root_.Erdos1179.erdos_1179.variants.lower_bound := by
  intro G _ _ ε _ hε A hA
  classical
  have hsurj : Set.SurjOn (fun S : Finset G ↦ ∑ x ∈ S, x) ↑A.powerset
      ↑(Finset.univ : Finset G) := by
    intro g _
    obtain ⟨S, hS⟩ := Finset.card_pos.mp (repCount_pos hε hA g)
    obtain ⟨hSA, hsum⟩ := Finset.mem_filter.mp hS
    exact ⟨S, hSA, hsum⟩
  simpa using Finset.card_le_card_of_surjOn _ hsurj

end ErdosSwarm.Erdos1179
