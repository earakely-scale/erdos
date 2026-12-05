import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The full-row coefficient for Erdős problem 530

These lemmas check the arithmetic in “The coefficient and its scope” in
`experiments/erdos530/lower-middle-energy2/full-rows/NOTES.md`. Theorem 1 of that note
remains a paper proof. The comparison coefficient `2 / (3 * Real.sqrt 3)` appears in
the October 2026 sidon-palomar report and in Dohyun Park's lower bound.
-/

namespace ErdosSwarm.Erdos530FullRows

/-- The square of the full-row coefficient at template load `11 / 6`. -/
theorem coeff_sq : (11 / 36 * Real.sqrt (11 / 6)) ^ 2 = 1331 / 7776 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 6)]
  norm_num

/-- The full-row coefficient exceeds the general lower-bound coefficient. -/
theorem c0_lt_coeff : 2 / (3 * Real.sqrt 3) < 11 / 36 * Real.sqrt (11 / 6) := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [coeff_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- At template load `4 / 3`, the gain over the general coefficient is `Real.sqrt 3 / 108`. -/
theorem gain_at_four_thirds :
    25 / (36 * Real.sqrt 3) - 2 / (3 * Real.sqrt 3) = Real.sqrt 3 / 108 := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end ErdosSwarm.Erdos530FullRows
