import ErdosSwarm

/-! The bound over arbitrary types and its attainment on five points. -/

open Finset ErdosSwarm.Erdos20 ErdosSwarm.Erdos20.Triples

example {α : Type} [DecidableEq α] (T : Finset (Finset α))
    (hu : ∀ A ∈ T, A.card = 3)
    (hi : ∀ A ∈ T, ∀ B ∈ T, (A ∩ B).Nonempty)
    (hf : ¬ HasFlower 4 T) : T.card ≤ 10 :=
  intersecting_four_le_ten hu
    (fun A ha B hb => not_disjoint_iff_nonempty_inter.mpr (hi A ha B hb)) hf

example : IsGreatest {n : ℕ | ∃ T : Finset (Finset (Fin 5)), T.card = n ∧
    (∀ A ∈ T, A.card = 3) ∧ Intersecting T ∧ ¬ HasFlower 4 T} 10 := by
  refine ⟨intersecting_four_sharp, ?_⟩
  rintro n ⟨T,rfl,hu,hi,hf⟩
  exact intersecting_four_le_ten hu hi hf

#print axioms intersecting_four_le_ten
#print axioms intersecting_four_sharp
