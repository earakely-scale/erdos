import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The five-cycle deficit for Erdős #530

With vertex deletion probability `ε`, the empty set, a singleton, and an adjacent
pair contribute to the independence-number deficit of the five-cycle. Their total
falls below the threshold proposed in Lemma C whenever `0 < ε ≤ 1/4`.
See `experiments/erdos530/upper-marginal-sharp/NOTES.md` §8 for the counting formula.
-/

namespace ErdosSwarm.Erdos530LemmaCFive

/-- The five-cycle deficit is strictly smaller than the threshold in Lemma C. -/
theorem c5_deficit_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) :
    2 * ε ^ 5 + 5 * (1 - ε) * ε ^ 4 + 5 * (1 - ε) ^ 2 * ε ^ 3
      < 2 * ε ^ ((5 : ℝ) / 2) := by
  let s := Real.sqrt ε
  have hs : 0 < s := Real.sqrt_pos.2 h0
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt h0.le
  have hs_half : s ≤ 1 / 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hpow : ε ^ ((5 : ℝ) / 2) = s ^ 5 := by
    rw [show (5 : ℝ) / 2 = 1 / 2 * (5 : ℕ) by norm_num,
      Real.rpow_mul_natCast h0.le, ← Real.sqrt_eq_rpow]
  have hfactor : 0 < 2 - (s + 4 * s ^ 2 + 2 * s ^ 3) := by
    have hbound : s + 4 * s ^ 2 + 2 * s ^ 3 ≤
        1 / 2 + 4 * (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2 : ℝ) ^ 3 := by gcongr
    linarith
  have hone : 0 < 1 - s := by linarith
  rw [← sub_pos, hpow, ← hs_sq]
  calc
    0 < s ^ 5 * (1 - s) ^ 2 * (2 - (s + 4 * s ^ 2 + 2 * s ^ 3)) := by positivity
    _ = _ := by ring

end ErdosSwarm.Erdos530LemmaCFive
