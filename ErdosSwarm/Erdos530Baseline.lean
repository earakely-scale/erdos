import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# The maximum of the baseline for Erdős problem 530

These lemmas prove the pointwise bound and its attainment in §6 of
`experiments/erdos530/lower-middle-energy/NOTES.md`. The conclusion of §6 that
the supremum of the right-hand side of (9) is `(2/(3√3) + o(1))√N` remains a paper proof.
The coefficient occurs in the universal Sidon subset bound of the October 2026
sidon-palomar report and in Dohyun Park's independent proof.
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) ·
[Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
-/

namespace ErdosSwarm.Erdos530Baseline

/-- The normalized baseline is at most the universal lower-bound coefficient. -/
theorem baseline_le (c : ℝ) (hc : 0 < c) :
    1 / (2 * Real.sqrt c) - 1 / (8 * (c * Real.sqrt c)) ≤ 2 / (3 * Real.sqrt 3) := by
  set t := Real.sqrt c
  set r := Real.sqrt 3
  have ht : 0 < t := Real.sqrt_pos.2 hc
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have ht_sq : t ^ 2 = c := Real.sq_sqrt hc.le
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_cube : r ^ 3 = 3 * r := by rw [pow_succ, hr_sq]
  have hfactor : 0 ≤ (2 * t - r) ^ 2 * (4 * t + r) := by positivity
  rw [← ht_sq]
  field_simp
  nlinarith only [hr_cube, hfactor]

/-- The baseline attains its upper bound at modulus-to-size ratio `3 / 4`. -/
theorem baseline_at :
    1 / (2 * Real.sqrt (3 / 4)) - 1 / (8 * ((3 / 4 : ℝ) * Real.sqrt (3 / 4))) =
      2 / (3 * Real.sqrt 3) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show Real.sqrt 4 = 2 by norm_num]
  field_simp
  ring

end ErdosSwarm.Erdos530Baseline
