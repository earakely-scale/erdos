import ErdosSwarm

/-! Check the three-edge covers of `K₅` for Erdős #21 through the root import. -/

open ErdosSwarm.Erdos21

/-- The covers are the three-edge sets of two-subsets of `Fin 5` whose union is `Fin 5`. -/
example : kFiveCovers = (((Finset.univ : Finset (Fin 5)).powersetCard 2).powersetCard 3).filter
    (fun C => C.biUnion id = Finset.univ) := rfl

example : ((((Finset.univ : Finset (Fin 5)).powersetCard 2).powersetCard 3).filter
    (fun C => C.biUnion id = Finset.univ)).card = 30 := kFiveCovers_card

example : ∀ A ∈ kFiveCovers, ∀ B ∈ kFiveCovers, ∀ C ∈ kFiveCovers, ∃ D ∈ kFiveCovers,
    (D ∩ A).Nonempty ∧ (D ∩ B).Nonempty ∧ (D ∩ C).Nonempty :=
  exists_kFiveCover_meeting_three

/-- `{{0,1},{0,2},{3,4}}` is a three-edge cover. -/
theorem sample_mem : ({{0, 1}, {0, 2}, {3, 4}} : Finset (Finset (Fin 5))) ∈ kFiveCovers := by
  decide +kernel

/-- The theorem with that cover repeated three times. -/
example : ∃ D ∈ kFiveCovers,
    (D ∩ {{0, 1}, {0, 2}, {3, 4}}).Nonempty ∧ (D ∩ {{0, 1}, {0, 2}, {3, 4}}).Nonempty ∧
      (D ∩ {{0, 1}, {0, 2}, {3, 4}}).Nonempty :=
  exists_kFiveCover_meeting_three _ sample_mem _ sample_mem _ sample_mem

#print axioms kFiveCovers_card
#print axioms exists_kFiveCover_meeting_three
