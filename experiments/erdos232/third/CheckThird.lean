import ErdosSwarm

/-! # Checking the triangle bound `m₁ ≤ 1/3` for Erdős Problem 232

FC `erdos_232` asks for `m₁ ≤ 1/4` (proved by Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki, who
get `0.247`). This is the classical elementary bound: three translates of `A ∩ B_R` along the
vertices of a unit equilateral triangle are pairwise disjoint and lie in `B_{R+1}`. -/

open MeasureTheory Metric

/-- The definitions are the FC ones. -/
example (A : Set (EuclideanSpace ℝ (Fin 2))) (R : ℝ) :
    Erdos232.ballDensity A R =
      (volume (A ∩ ball 0 R)).toReal / (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) R)).toReal :=
  rfl

example : Erdos232.m₁ = sSup {d : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin 2)),
    NullMeasurableSet A volume ∧ Erdos214.UnitDistanceAvoiding A ∧ Erdos232.upperDensity A = d} :=
  rfl

example (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Erdos232.upperDensity A = Filter.limsup (Erdos232.ballDensity A) Filter.atTop :=
  rfl

/-- The main bound. -/
example : Erdos232.m₁ ≤ 1 / 3 := ErdosSwarm.Erdos232.m₁_le_third

/-- For every measurable unit-distance-avoiding set. -/
example (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) : Erdos232.upperDensity A ≤ 1 / 3 :=
  ErdosSwarm.Erdos232.upperDensity_le_third hA hfree

/-- The volume form: three disjoint translates of `A ∩ B_R` fit in `B_{R+1}`. -/
example (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) (R : ℝ) :
    3 * volume (A ∩ ball 0 R) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (R + 1)) :=
  ErdosSwarm.Erdos232.three_mul_volume_le hA hfree R

/-- The finite-radius form: `ballDensity A R ≤ (1/3)(1 + 1/R)²`, e.g. `≤ 4/3` at `R = 1`. -/
example (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) : Erdos232.ballDensity A 1 ≤ 4 / 3 := by
  have h := ErdosSwarm.Erdos232.ballDensity_le hA hfree (R := 1) one_pos
  norm_num at h
  linarith

/-- The triangle `0, u, v` is equilateral with side `1`. -/
example : ‖ErdosSwarm.Erdos232.u‖ = 1 ∧ ‖ErdosSwarm.Erdos232.v‖ = 1 ∧
    ‖ErdosSwarm.Erdos232.u - ErdosSwarm.Erdos232.v‖ = 1 :=
  ⟨ErdosSwarm.Erdos232.norm_u, ErdosSwarm.Erdos232.norm_v, ErdosSwarm.Erdos232.norm_u_sub_v⟩

/-- The whole plane is not unit-distance-avoiding (so the hypothesis is not vacuous for big sets),
while the empty set is. -/
example : ¬ Erdos214.UnitDistanceAvoiding (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  exact h 0 trivial ErdosSwarm.Erdos232.u trivial (by rw [dist_comm, dist_zero_right,
    ErdosSwarm.Erdos232.norm_u])

#print axioms ErdosSwarm.Erdos232.m₁_le_third
#print axioms ErdosSwarm.Erdos232.upperDensity_le_third
#print axioms ErdosSwarm.Erdos232.three_mul_volume_le
#print axioms ErdosSwarm.Erdos232.ballDensity_le
