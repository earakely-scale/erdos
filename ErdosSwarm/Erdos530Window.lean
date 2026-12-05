import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The quadratic window bound for Erdős problem 530

This proves the implication in display (1) of Theorem 1 in
`experiments/erdos530/lower-middle-energy/NOTES.md`, §1. The window count giving
its hypothesis and the asymptotic formula `s(A_k) = (1 + o(1)) √(kL)` remain
paper proofs. The October 2026 sidon-palomar report, Proposition 8.5, gives the
related window count for a fixed number of rows.
-/

namespace ErdosSwarm.Erdos530Window

/-- An explicit upper bound for the size `s` of a Sidon subset satisfying the window inequality. -/
theorem window_bound (k L s : ℝ) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (h : s ≤ Real.sqrt (k * L) + Real.sqrt (k * s)) :
    s ≤ Real.sqrt (k * L) + k / 2 + Real.sqrt (k * Real.sqrt (k * L) + k ^ 2 / 4) := by
  set a := Real.sqrt (k * L)
  set r := Real.sqrt (k * s)
  have hr : r ^ 2 = k * s := Real.sq_sqrt (mul_nonneg hk hs)
  have hsq : (r - k / 2) ^ 2 ≤ k * a + k ^ 2 / 4 := by
    nlinarith only [hr, mul_le_mul_of_nonneg_left h hk]
  linarith only [h, Real.le_sqrt_of_sq_le hsq]

end ErdosSwarm.Erdos530Window
