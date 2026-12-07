import ErdosSwarm

/-!
Fixture for Erdős #1048, `erdos_1048.variants.diam_ge_two_is_best` (for `f = z^n` the component
of `{z : |f(z)| ≤ 1}` through `0` has diameter exactly `2`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Polynomial Metric

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1048.erdos_1048.variants.diam_ge_two_is_best :=
  ErdosSwarm.Results.erdos_1048_diam_best

section Literal

open Erdos1043

/-- The FC statement token for token (FC opens `Polynomial Erdos1043`). -/
example (n : ℕ) (hn : 1 ≤ n) :
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2 :=
  ErdosSwarm.Results.erdos_1048_diam_best n hn

end Literal

/-- The same statement with the qualified name `Erdos1043.levelSet`. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ediam (connectedComponentIn (Erdos1043.levelSet ((X : ℂ[X]) ^ n)) 0) = 2 :=
  ErdosSwarm.Results.erdos_1048_diam_best n hn

/-- FC's `levelSet f` is `{z | ‖f.eval z‖ ≤ 1}`. -/
example (f : ℂ[X]) : Erdos1043.levelSet f = {z : ℂ | ‖f.eval z‖ ≤ 1} := rfl

/-- For `n ≥ 1` the level set of `z^n` is the closed unit disk. -/
example (n : ℕ) (hn : 1 ≤ n) : Erdos1043.levelSet ((X : ℂ[X]) ^ n) = closedBall 0 1 :=
  ErdosSwarm.Erdos1048.levelSet_X_pow hn

/-- `n = 0` is excluded for a reason: `z^0 = 1` has level set all of `ℂ`, of infinite diameter. -/
example : Erdos1043.levelSet ((X : ℂ[X]) ^ 0) = Set.univ := by
  ext z
  simp [Erdos1043.levelSet]

/-- Instances `n = 1` and `n = 7`. -/
example : ediam (connectedComponentIn (Erdos1043.levelSet (X : ℂ[X])) 0) = 2 := by
  simpa using ErdosSwarm.Results.erdos_1048_diam_best 1 le_rfl

example : ediam (connectedComponentIn (Erdos1043.levelSet ((X : ℂ[X]) ^ 7)) 0) = 2 :=
  ErdosSwarm.Results.erdos_1048_diam_best 7 (by norm_num)

/-- The unit disk has extended diameter `2`, and `1`, `-1` are in the level set of `z^3`. -/
example : ediam (closedBall (0 : ℂ) 1) = 2 := ErdosSwarm.Erdos1048.ediam_closedBall_zero_one

example : (1 : ℂ) ∈ Erdos1043.levelSet ((X : ℂ[X]) ^ 3) ∧
    (-1 : ℂ) ∈ Erdos1043.levelSet ((X : ℂ[X]) ^ 3) := by
  simp [Erdos1043.levelSet]

#print axioms ErdosSwarm.Results.erdos_1048_diam_best
#print axioms ErdosSwarm.Erdos1048.diam_ge_two_is_best
