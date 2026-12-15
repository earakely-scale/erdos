import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The tight clique induction step for Erdős #530

Section 5 of `experiments/erdos530/upper-marginal-sharp/NOTES.md` removes a heaviest
vertex of weight `a` from a clique. If its retention probability is `q` and the
remaining clique has expected maximum weight `Y`, the new expectation is
`(1 - q) * Y + q * a`. Subtracting its square from the squared upper bound gives
`q / (2 - q) * ((2 - q) * Y - (1 - q) * a) ^ 2`.
-/

namespace ErdosSwarm.Erdos530CliqueStep

/-- The normalized quadratic in the clique induction step is nonnegative. -/
theorem clique_step_poly {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (y : ℝ) :
    0 ≤ q / (2 - q) - q ^ 2 + q * (2 - q) * y ^ 2 - 2 * q * (1 - q) * y := by
  have hden : 0 < 2 - q := sub_pos.mpr (hq1.trans one_lt_two)
  calc
    0 ≤ q / (2 - q) * ((2 - q) * y - (1 - q)) ^ 2 :=
      mul_nonneg (div_nonneg hq0.le hden.le) (sq_nonneg _)
    _ = _ := by
      field_simp [hden.ne']
      ring

/-- The normalized quadratic vanishes at `y = (1 - q) / (2 - q)`. -/
theorem clique_step_poly_eq {q : ℝ} (hq1 : q < 1) :
    q / (2 - q) - q ^ 2 + q * (2 - q) * ((1 - q) / (2 - q)) ^ 2
      - 2 * q * (1 - q) * ((1 - q) / (2 - q)) = 0 := by
  have hden : 0 < 2 - q := sub_pos.mpr (hq1.trans one_lt_two)
  field_simp [hden.ne']
  ring

/-- Adding the vertex of weight `a` satisfies the clique bound with coefficient `q / (2 - q)`. -/
theorem clique_step {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a Y : ℝ) :
    (1 - q) * Y + q * a ≤ Real.sqrt (a ^ 2 * (q / (2 - q)) + Y ^ 2) := by
  have hden : 0 < 2 - q := sub_pos.mpr (hq1.trans one_lt_two)
  apply Real.le_sqrt_of_sq_le
  apply sub_nonneg.mp
  calc
    0 ≤ q / (2 - q) * ((2 - q) * Y - (1 - q) * a) ^ 2 :=
      mul_nonneg (div_nonneg hq0.le hden.le) (sq_nonneg _)
    _ = _ := by
      field_simp [hden.ne']
      ring

end ErdosSwarm.Erdos530CliqueStep
