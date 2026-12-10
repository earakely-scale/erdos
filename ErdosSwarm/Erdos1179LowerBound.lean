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

/-- A random `k`-subset is never balanced when `2 ^ k < |G|`: every balanced `k`-subset `A`
would satisfy `|G| ≤ 2 ^ |A| = 2 ^ k` by `lower_bound`, so the numerator of
`successProbability` counts the empty set. -/
theorem successProbability_eq_zero {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) {k : ℕ}
    (hk : 2 ^ k < Fintype.card G) : successProbability G ε k = 0 := by
  classical
  unfold successProbability
  rw [Finset.card_eq_zero.mpr, Nat.cast_zero, zero_div]
  rw [Finset.filter_eq_empty_iff]
  intro A hA hbal
  have hcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
  have hle := lower_bound ε hε₀ hε A hbal
  rw [hcard] at hle
  omega

/-- If a random `k`-subset is balanced with positive probability, then `|G| ≤ 2 ^ k`. -/
theorem card_le_of_successProbability_pos {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) {k : ℕ}
    (hpos : 0 < successProbability G ε k) : Fintype.card G ≤ 2 ^ k := by
  by_contra h
  rw [successProbability_eq_zero hε₀ hε (Nat.lt_of_not_le h)] at hpos
  exact lt_irrefl 0 hpos

end ErdosSwarm.Erdos1179
