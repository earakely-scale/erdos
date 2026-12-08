import FormalConjectures.ErdosProblems.«21»

/-!
# A nine-member Erdős–Lovász family of four-element sets

Label the ten edges of the complete graph on five vertices from `0` to `9` in lexicographic
order of their endpoints. The family contains the five vertex stars. Its four other members
each contain the new point `10` and three edges covering all five vertices. This gives the
upper bound in Tripathi's `f 4 = 9`, recorded in `FormalConjectures.ErdosProblems.«21»`.
-/

namespace ErdosSwarm.Erdos21

/-- Nine four-element sets witness the upper bound on `f 4`. -/
theorem f_four_le : Erdos21.f 4 ≤ 9 := by
  let F : Finset (Finset ℕ) :=
    {{0, 1, 2, 3}, {0, 4, 5, 6}, {1, 4, 7, 8}, {2, 5, 7, 9}, {3, 6, 8, 9},
     {0, 1, 9, 10}, {0, 7, 8, 10}, {1, 5, 6, 10}, {2, 3, 4, 10}}
  apply Nat.sInf_le
  refine ⟨F, ⟨by decide, by decide, ?_⟩, by decide⟩
  intro S hS
  -- Extend the points of S on the support to one of its 165 triples.
  obtain ⟨T, hST, hT, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.inter_subset_right : S ∩ Finset.range 11 ⊆ Finset.range 11)
    ((Finset.card_le_card Finset.inter_subset_left).trans hS)
    (by decide : 3 ≤ (Finset.range 11).card)
  have miss : ∀ T ∈ (Finset.range 11).powersetCard 3, ∃ A ∈ F, Disjoint T A := by decide +kernel
  obtain ⟨A, hA, hTA⟩ := miss T (Finset.mem_powersetCard.mpr ⟨hT, hcard⟩)
  have support : ∀ A ∈ F, A ⊆ Finset.range 11 := by decide
  refine ⟨A, hA, Finset.disjoint_left.mpr ?_⟩
  intro x hxS hxA
  exact Finset.disjoint_left.mp hTA (hST (Finset.mem_inter.mpr ⟨hxS, support A hA hxA⟩)) hxA

end ErdosSwarm.Erdos21
