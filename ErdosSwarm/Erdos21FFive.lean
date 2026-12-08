import FormalConjectures.ErdosProblems.«21»

/-!
# A thirteen-member Erdős–Lovász family of five-element sets

Thirteen five-element subsets of `{0, …, 16}`, found by a SAT search. The thirteen sets pairwise
intersect, and every four-point set misses at least one member. This gives the upper bound in
Barát–Wanless's `f 5 = 13`.
-/

namespace ErdosSwarm.Erdos21

/-- Thirteen five-element sets witness the upper bound on `f 5`. -/
theorem f_five_le : Erdos21.f 5 ≤ 13 := by
  let F : Finset (Finset ℕ) :=
    {{0, 1, 2, 3, 4}, {1, 7, 9, 13, 14}, {3, 9, 10, 12, 13}, {2, 5, 12, 14, 15},
     {0, 4, 7, 10, 14}, {1, 2, 8, 10, 11}, {0, 6, 9, 11, 15}, {3, 5, 6, 7, 8},
     {3, 10, 14, 15, 16}, {4, 6, 8, 13, 15}, {4, 5, 11, 13, 16}, {1, 6, 7, 12, 16},
     {0, 8, 9, 12, 16}}
  apply Nat.sInf_le
  refine ⟨F, ⟨by decide, by decide, ?_⟩, by decide⟩
  intro S hS
  -- Extend the points of S on the support to one of its 2380 four-point sets.
  obtain ⟨T, hST, hT, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.inter_subset_right : S ∩ Finset.range 17 ⊆ Finset.range 17)
    ((Finset.card_le_card Finset.inter_subset_left).trans hS)
    (by decide : 4 ≤ (Finset.range 17).card)
  have miss : ∀ T ∈ (Finset.range 17).powersetCard 4, ∃ A ∈ F, Disjoint T A := by decide +kernel
  obtain ⟨A, hA, hTA⟩ := miss T (Finset.mem_powersetCard.mpr ⟨hT, hcard⟩)
  have support : ∀ A ∈ F, A ⊆ Finset.range 17 := by decide
  refine ⟨A, hA, Finset.disjoint_left.mpr ?_⟩
  intro x hxS hxA
  exact Finset.disjoint_left.mp hTA (hST (Finset.mem_inter.mpr ⟨hxS, support A hA hxA⟩)) hxA

end ErdosSwarm.Erdos21
