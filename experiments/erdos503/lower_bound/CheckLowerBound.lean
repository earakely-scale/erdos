import ErdosSwarm

/-!
# Checks for Alweiss's lower bound in Erdős Problem 503

The FC statement is restated token for token. The simplex vertices are checked at `n = 1, 2`,
and the pair-sum set has `C(n + 1, 2)` points.
-/

open scoped EuclideanGeometry

namespace Erdos503

set_option linter.unusedVariables false in
theorem erdos_503.variants.lower_bound' (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m :=
  ErdosSwarm.Results.erdos_503_variants_lower_bound n

end Erdos503

open ErdosSwarm.Erdos503

/-- In `ℝ²` the simplex constant is `(1 + √3) / 2`, and `2c² - 2c - 1 = 0`. -/
example : (2 : ℝ) * simplexC 2 ^ 2 - 2 * simplexC 2 - 1 = 0 := simplexC_eq (by norm_num)

example : simplexC 2 = (1 + Real.sqrt 3) / 2 := by
  unfold simplexC
  norm_num

/-- All three vertices of the triangle in `ℝ²` are at squared distance `2`. -/
example : ∀ i j : Fin 3, i ≠ j → ‖vtx 2 i - vtx 2 j‖ ^ 2 = 2 := fun _ _ h => norm_sq_vtx_sub h

/-- `C(3, 2) = 3` pair sums in `ℝ²`, and `C(2, 2) = 1` in `ℝ¹`. -/
example : (pairSums (vtx 2)).ncard = 3 := ncard_pairSums fun _ _ h => norm_sq_vtx_sub h

example : (pairSums (vtx 1)).ncard = 1 := ncard_pairSums fun _ _ h => norm_sq_vtx_sub h

/-- The isosceles property holds for the pair sums of any regular simplex. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {u : Fin m → E}
    (hu : ∀ i j, i ≠ j → ‖u i - u j‖ ^ 2 = 2) :
    (pairSums u).Triplewise (IsIsosceles · · ·) := triplewise_isIsosceles_pairSums hu

set_option linter.unusedVariables false in
/-- `n = 0`: the bound `C(1, 2) = 0` is met by a nonempty one-point set. -/
example : ∃ m ∈ {(A.ncard) | (A : Set (ℝ^0)) (hA : A.IsIsosceles)}, (0 + 1).choose 2 ≤ m :=
  lower_bound 0

/-- info: 'ErdosSwarm.Results.erdos_503_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_503_variants_lower_bound

/-- info: 'ErdosSwarm.Erdos503.triplewise_isIsosceles_pairSums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms triplewise_isIsosceles_pairSums
