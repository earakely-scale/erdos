import FormalConjectures.ErdosProblems.«21»

/-!
# A six-member Erdős–Lovász family of triples

Delete the line `{2, 4, 5}` from the Fano plane. The six remaining lines give the upper
bound in Tripathi's value `f 3 = 6`, recorded in `FormalConjectures.ErdosProblems.«21»`.
-/

namespace ErdosSwarm.Erdos21

/-- Six lines of the Fano plane form an Erdős–Lovász family of order three. -/
theorem f_three_le : Erdos21.f 3 ≤ 6 := by
  let F : Finset (Finset ℕ) :=
    {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}}
  apply Nat.sInf_le
  refine ⟨F, ⟨by decide, by decide, ?_⟩, by decide⟩
  intro S hS
  -- Extend the points of S in the plane to a pair of points in the plane.
  obtain ⟨T, hST, hT, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.inter_subset_right : S ∩ Finset.range 7 ⊆ Finset.range 7)
    ((Finset.card_le_card Finset.inter_subset_left).trans hS)
    (by decide : 2 ≤ (Finset.range 7).card)
  have miss : ∀ T ∈ (Finset.range 7).powersetCard 2, ∃ A ∈ F, Disjoint T A := by decide
  obtain ⟨A, hA, hTA⟩ := miss T (Finset.mem_powersetCard.mpr ⟨hT, hcard⟩)
  have support : ∀ A ∈ F, A ⊆ Finset.range 7 := by decide
  refine ⟨A, hA, Finset.disjoint_left.mpr ?_⟩
  intro x hxS hxA
  exact Finset.disjoint_left.mp hTA (hST (Finset.mem_inter.mpr ⟨hxS, support A hA hxA⟩)) hxA

end ErdosSwarm.Erdos21
