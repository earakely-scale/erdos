import ErdosSwarm

/-! Root-import checks for the rank-two, three-petal threshold `Erdos20.f 2 3 = 7`: the threshold,
the six-edge obstruction (two disjoint triangles) and the seven-edge guarantee. -/

namespace CheckRankTwo

/-- The threshold. -/
theorem f_two_three : _root_.Erdos20.f 2 3 = 7 :=
  ErdosSwarm.Erdos20.f_two_three

/-- The explicit obstruction: two disjoint triangles on `Fin 6`. -/
example : ErdosSwarm.Erdos20.twoTriangles =
    {{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}} := rfl

example : ErdosSwarm.Erdos20.twoTriangles.card = 6 ∧
    ∀ A ∈ ErdosSwarm.Erdos20.twoTriangles, A.card = 2 :=
  ⟨ErdosSwarm.Erdos20.twoTriangles_card, ErdosSwarm.Erdos20.twoTriangles_uniform⟩

example : ¬ ∃ G ⊆ ErdosSwarm.Erdos20.twoTriangles, G.card = 3 ∧ ∃ K : Finset (Fin 6),
    ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K :=
  ErdosSwarm.Erdos20.twoTriangles_no_sunflower

/-- The obstruction in the `Set` form used by `Erdos20.f`. -/
theorem six_edges_no_sunflower :
    ∃ F : Set (Set (Fin 6)), (∀ A ∈ F, A.ncard = 2) ∧ F.ncard = 6 ∧
      ¬ ∃ S ⊆ F, S.ncard = 3 ∧ IsSunflower S :=
  ErdosSwarm.Erdos20.exists_two_uniform_six_no_sunflower

/-- The guarantee for finset families over any ground type. -/
theorem seven_finset_edges {α : Type*} [DecidableEq α] (T : Finset (Finset α))
    (hT : ∀ A ∈ T, A.card = 2) (hcard : 7 ≤ T.card) :
    ∃ G ⊆ T, G.card = 3 ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K :=
  ErdosSwarm.Erdos20.exists_finset_sunflower_three_of_seven_le T hT hcard

/-- The guarantee in the `Set` form used by `Erdos20.f`. -/
theorem seven_edges {α : Type} {F : Set (Set α)} (hu : ∀ A ∈ F, A.ncard = 2)
    (hF : 7 ≤ F.ncard) : ∃ S ⊆ F, S.ncard = 3 ∧ IsSunflower S :=
  ErdosSwarm.Erdos20.exists_sunflower_three_of_seven_le hu hF

/-- Seven edges of `K₄` plus a disjoint edge still contain a three-petal sunflower. -/
example : ∃ G ⊆ ({{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {4, 5}} :
    Finset (Finset (Fin 6))), G.card = 3 ∧ ∃ K : Finset (Fin 6),
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K :=
  ErdosSwarm.Erdos20.exists_finset_sunflower_three_of_seven_le _ (by decide) (by decide)

/-- Consistent with the accepted transversal bound `2 ^ 2 < f 2 3`. -/
example : 2 ^ 2 < Erdos20.f 2 3 := ErdosSwarm.Erdos20.pow_lt_f (n := 2) (k := 2) (by decide) (by decide)

example : Erdos20.f 2 3 ≠ 6 := by rw [ErdosSwarm.Erdos20.f_two_three]; decide

#print axioms ErdosSwarm.Erdos20.f_two_three
#print axioms ErdosSwarm.Erdos20.twoTriangles_no_sunflower
#print axioms ErdosSwarm.Erdos20.exists_two_uniform_six_no_sunflower
#print axioms ErdosSwarm.Erdos20.exists_finset_sunflower_three_of_seven_le
#print axioms ErdosSwarm.Erdos20.exists_sunflower_three_of_seven_le

end CheckRankTwo
