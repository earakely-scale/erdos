import ErdosSwarm

/-! Root-import checks for the rank-two, four-petal bounds `10 < Erdos20.f 2 4` and
`10 ^ r < Erdos20.f (2 * r) 4`: the ten-edge family, its lack of a four-petal sunflower, both
bounds, and the instance `100 < Erdos20.f 4 4`. -/

namespace CheckFourPetal

open Erdos20 (f)

/-- The explicit family: `K₅` on `{0, …, 4}` minus `{0, 1}`, `{1, 2}`, `{3, 4}`, plus the star
from `5` to `6`, `7`, `8`. -/
example : ErdosSwarm.Erdos20.tenEdges =
    {{0, 2}, {0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {5, 6}, {5, 7}, {5, 8}} := rfl

/-- Ten members, each with two elements. -/
example : ErdosSwarm.Erdos20.tenEdges.card = 10 ∧
    ∀ A ∈ ErdosSwarm.Erdos20.tenEdges, A.card = 2 :=
  ⟨ErdosSwarm.Erdos20.tenEdges_card, ErdosSwarm.Erdos20.tenEdges_uniform⟩

/-- Every vertex has degree at most 3, and no four edges are pairwise disjoint. -/
example : ∀ x : Fin 9, (ErdosSwarm.Erdos20.tenEdges.filter (x ∈ ·)).card ≤ 3 := by
  decide +kernel

example : ¬ ∃ G ⊆ ErdosSwarm.Erdos20.tenEdges, G.card = 4 ∧
    (G : Set (Finset (Fin 9))).Pairwise Disjoint := by
  rintro ⟨G, hGT, hG, hdis⟩
  apply ErdosSwarm.Erdos20.tenEdges_no_sunflower
  exact ⟨G, hGT, hG, ∅, fun A hA B hB hne =>
    Finset.disjoint_iff_inter_eq_empty.mp (hdis hA hB hne)⟩

/-- No four-petal sunflower, finset form. -/
example : ¬ ∃ G ⊆ ErdosSwarm.Erdos20.tenEdges, G.card = 4 ∧ ∃ K : Finset (Fin 9),
    ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K :=
  ErdosSwarm.Erdos20.tenEdges_no_sunflower

/-- No four-petal sunflower, in the `Set` form used by `Erdos20.f`. -/
example : ∃ F : Set (Set (Fin 9)), (∀ A ∈ F, A.ncard = 2) ∧ F.ncard = 10 ∧
    ¬ ∃ S ⊆ F, S.ncard = 4 ∧ IsSunflower S :=
  ErdosSwarm.Erdos20.exists_two_uniform_ten_no_sunflower_four

/-- The two exported bounds. -/
theorem ten_lt_f_two_four : 10 < _root_.Erdos20.f 2 4 :=
  ErdosSwarm.Erdos20.ten_lt_f_two_four

theorem ten_pow_lt_f_two_mul_four : ∀ r : ℕ, 1 ≤ r → 10 ^ r < _root_.Erdos20.f (2*r) 4 :=
  ErdosSwarm.Erdos20.ten_pow_lt_f_two_mul_four

/-- The instance `r = 2`. -/
example : 100 < Erdos20.f 4 4 := ErdosSwarm.Erdos20.ten_pow_lt_f_two_mul_four 2 (by decide)

/-- The accepted transversal bound gives only `9 < f 2 4`. -/
example : 3 ^ 2 < f 2 4 := ErdosSwarm.Erdos20.pow_lt_f (n := 2) (k := 3) (by decide) (by decide)

/-- Consistent with `r = 1`. -/
example : 10 ^ 1 < f (2 * 1) 4 := ErdosSwarm.Erdos20.ten_pow_lt_f_two_mul_four 1 le_rfl

#print axioms ErdosSwarm.Erdos20.tenEdges_no_sunflower
#print axioms ErdosSwarm.Erdos20.exists_two_uniform_ten_no_sunflower_four
#print axioms ErdosSwarm.Erdos20.ten_lt_f_two_four
#print axioms ErdosSwarm.Erdos20.ten_pow_lt_f_two_mul_four

end CheckFourPetal
