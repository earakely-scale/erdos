import Mathlib

/-!
# Erdős Problem 627: counting subsets that contain, or avoid, a set
-/

namespace ErdosSwarm.Erdos627

/-- Inside `U`, as many subsets contain `F ⊆ U` as avoid it: `2 ^ (|U| - |F|)` each. -/
theorem card_filter_powerset {α : Type*} [DecidableEq α] (U F : Finset α) (hF : F ⊆ U) :
    (U.powerset.filter (F ⊆ ·)).card = 2 ^ (U.card - F.card) ∧
    (U.powerset.filter (Disjoint F ·)).card = 2 ^ (U.card - F.card) := by
  have hsd : (U \ F).card = U.card - F.card := Finset.card_sdiff_of_subset hF
  have hdis : U.powerset.filter (Disjoint F ·) = (U \ F).powerset := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  refine ⟨?_, by rw [hdis, Finset.card_powerset, hsd]⟩
  rw [← hsd, ← Finset.card_powerset]
  refine Finset.card_nbij' (fun E => E \ F) (fun A => A ∪ F) ?_ ?_ ?_ ?_
  · intro E hE
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hE
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    exact Finset.sdiff_subset_sdiff hE.1 le_rfl
  · intro A hA
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hA
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
    exact ⟨Finset.union_subset (hA.trans Finset.sdiff_subset) hF, Finset.subset_union_right⟩
  · intro E hE
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hE
    exact Finset.sdiff_union_of_subset hE.2
  · intro A hA
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hA
    show (A ∪ F) \ F = A
    rw [Finset.union_sdiff_right]
    exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left hA Finset.sdiff_disjoint)

end ErdosSwarm.Erdos627
