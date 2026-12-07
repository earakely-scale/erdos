import FormalConjectures.ErdosProblems.«1048»

/-!
# Erdős #1048: for `f = z^n` the component of `{|f| ≤ 1}` through `0` has diameter exactly `2`

Erdős, Herzog and Piranian showed that for a monic `f` with all roots in `|z| ≤ r ≤ 1/2`, the
component of `{z : |f(z)| ≤ 1}` containing `0` has diameter at least `2` (FC
`erdos_1048.variants.diam_ge_two`). The polynomial `f(z) = z^n` shows that `2` is best possible
(FC `erdos_1048.variants.diam_ge_two_is_best`): for `n ≥ 1`, `|z^n| ≤ 1` exactly when `|z| ≤ 1`,
so the level set is the closed unit disk. The disk is convex, hence preconnected, so it is its own
component through `0`, and its diameter is `2`.
-/

open Polynomial Metric

namespace ErdosSwarm.Erdos1048

/-- For `n ≥ 1`, the FC level set `{z | ‖z^n‖ ≤ 1}` is the closed unit disk. -/
theorem levelSet_X_pow {n : ℕ} (hn : 1 ≤ n) :
    Erdos1043.levelSet ((X : ℂ[X]) ^ n) = closedBall 0 1 := by
  ext z
  simp only [Erdos1043.levelSet, Set.mem_ofPred_eq, eval_pow, eval_X, norm_pow, mem_closedBall,
    dist_zero_right]
  exact pow_le_one_iff_of_nonneg (norm_nonneg z) (by omega)

/-- The closed unit disk of `ℂ` has extended diameter `2`. -/
theorem ediam_closedBall_zero_one : ediam (closedBall (0 : ℂ) 1) = 2 := by
  have h := diam_closedBall_eq (0 : ℂ) zero_le_one
  rw [mul_one] at h
  rw [← ENNReal.ofReal_toReal (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).ediam_ne_top]
  change ENNReal.ofReal (diam (closedBall (0 : ℂ) 1)) = 2
  rw [h, ENNReal.ofReal_ofNat]

/-- FC `erdos_1048.variants.diam_ge_two_is_best`: for `f = z^n` with `n ≥ 1`, the component of
`{z : |f(z)| ≤ 1}` containing `0` is the closed unit disk, of diameter exactly `2`. -/
theorem diam_ge_two_is_best (n : ℕ) (hn : 1 ≤ n) :
    ediam (connectedComponentIn (Erdos1043.levelSet ((X : ℂ[X]) ^ n)) 0) = 2 := by
  rw [levelSet_X_pow hn,
    (convex_closedBall (0 : ℂ) 1).isPreconnected.connectedComponentIn (mem_closedBall_self
      zero_le_one)]
  exact ediam_closedBall_zero_one

end ErdosSwarm.Erdos1048
