import ErdosSwarm.Erdos185Moser

/-!
# Moser's cube in dimension one

Every triple in the one-dimensional cube is collinear. The two endpoints attain
the resulting upper bound for `Erdos185.f3 1`.
-/

namespace ErdosSwarm.Erdos185DimOne

/-- Every subset of the one-dimensional real coordinate space is collinear. -/
theorem collinear_of_fin_one (s : Set (Fin 1 → ℝ)) : Collinear ℝ s := by
  unfold Collinear
  exact (Submodule.rank_le (vectorSpan ℝ s)).trans (by simp)

/-- Two is the largest size of a line-free subset of the one-dimensional ternary cube. -/
theorem f3_one : Erdos185.f3 1 = 2 := by
  apply le_antisymm
  · refine csSup_le ⟨0, ∅, by simp, rfl⟩ ?_
    rintro m ⟨A, hA, rfl⟩
    apply le_of_not_gt
    intro h
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
    exact hA x hx y hy z hz hxy hxz hyz (collinear_of_fin_one _)
  · calc
      2 = (Erdos185.level 1 1).card := by decide
      _ ≤ Erdos185.f3 1 := Erdos185.card_level_le_f3 1 1

end ErdosSwarm.Erdos185DimOne
