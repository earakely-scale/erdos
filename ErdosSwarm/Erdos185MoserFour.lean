import ErdosSwarm.Erdos185Moser

/-!
# A 32-point line-free set in Moser's four-dimensional cube

The level with exactly three coordinates different from `1` has 32 points. There are four
choices for the coordinate equal to `1`, and each other coordinate is either `0` or `2`.
-/

namespace ErdosSwarm.Erdos185

/-- Moser's cube problem in dimension 4: `f3 4 ≥ 32`. -/
theorem thirtytwo_le_f3_four : 32 ≤ Erdos185.f3 4 := calc
  32 = (level 4 3).card := by decide
  _ ≤ Erdos185.f3 4 := card_level_le_f3 4 3

end ErdosSwarm.Erdos185
