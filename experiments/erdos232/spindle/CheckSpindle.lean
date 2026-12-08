import ErdosSwarm

/-! # Checking the Moser spindle bound `m₁ ≤ 2/7` for Erdős Problem 232

FC `erdos_232` asks for `m₁ ≤ 1/4` (proved by Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki). This is
the classical elementary bound: seven translates of `A ∩ B_R` along the Moser spindle cover each
point at most twice (the spindle graph has independence number `2`) and lie in `B_{R+2}`. -/

open MeasureTheory Metric
open scoped ENNReal

/-- The main bound, which improves the triangle bound `1/3`. -/
example : Erdos232.m₁ ≤ 2 / 7 := ErdosSwarm.Erdos232.m₁_le_two_sevenths

example : (2 : ℝ) / 7 < 1 / 3 := by norm_num

example : Erdos232.m₁ ≤ 1 / 3 := ErdosSwarm.Erdos232.m₁_le_third

/-- For every measurable unit-distance-avoiding set. -/
example (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) : Erdos232.upperDensity A ≤ 2 / 7 :=
  ErdosSwarm.Erdos232.upperDensity_le_two_sevenths hA hfree

/-- The volume form: `7 λ(A ∩ B_R) ≤ 2 λ(B_{R+2})`. -/
example (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) (R : ℝ) :
    7 * volume (A ∩ ball 0 R) ≤ 2 * volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (R + 2)) :=
  ErdosSwarm.Erdos232.seven_mul_volume_le hA hfree R

/-- The general density step at `k = 3, m = 1, c = 1` recovers the triangle bound from
`three_mul_volume_le`. -/
example (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A volume)
    (hfree : Erdos214.UnitDistanceAvoiding A) : Erdos232.upperDensity A ≤ 1 / 3 :=
  ErdosSwarm.Erdos232.upperDensity_le_of_mul_le (k := 3) (m := 1) (c := 1) (by norm_num)
    (by norm_num) fun R _ => by
      have h := ENNReal.toReal_mono measure_ball_lt_top.ne
        (ErdosSwarm.Erdos232.three_mul_volume_le hA hfree R)
      simpa [ENNReal.toReal_mul] using h

section Spindle
open ErdosSwarm.Erdos232.Spindle

/-- The eleven spindle edges are unit distances. -/
example : ‖p 0 - p 1‖ = 1 ∧ ‖p 0 - p 2‖ = 1 ∧ ‖p 1 - p 2‖ = 1 ∧ ‖p 1 - p 3‖ = 1 ∧
    ‖p 2 - p 3‖ = 1 ∧ ‖p 0 - p 4‖ = 1 ∧ ‖p 0 - p 5‖ = 1 ∧ ‖p 4 - p 5‖ = 1 ∧
    ‖p 4 - p 6‖ = 1 ∧ ‖p 5 - p 6‖ = 1 ∧ ‖p 3 - p 6‖ = 1 :=
  ⟨norm_sub_eq_one rfl, norm_sub_eq_one rfl, norm_sub_eq_one rfl, norm_sub_eq_one rfl,
    norm_sub_eq_one rfl, norm_sub_eq_one rfl, norm_sub_eq_one rfl, norm_sub_eq_one rfl,
    norm_sub_eq_one rfl, norm_sub_eq_one rfl, norm_sub_eq_one rfl⟩

/-- No three spindle points are pairwise non-adjacent; e.g. `{0, 3}` is independent. -/
example : ∀ T : Finset (Fin 7), (∀ i ∈ T, ∀ j ∈ T, E i j = false) → T.card ≤ 2 :=
  card_le_two_of_indep

example : E 0 3 = false ∧ E 3 0 = false := by decide

/-- All seven points lie in the closed ball of radius `2`. -/
example (i : Fin 7) : ‖p i‖ ≤ 2 := norm_p_le i

end Spindle

#print axioms ErdosSwarm.Erdos232.m₁_le_two_sevenths
#print axioms ErdosSwarm.Erdos232.upperDensity_le_two_sevenths
#print axioms ErdosSwarm.Erdos232.seven_mul_volume_le
#print axioms ErdosSwarm.Erdos232.Spindle.card_le_two_of_indep
