import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The quadratic window bound for Erdős problem 530

This proves the implication in display (1) of Theorem 1 in
`experiments/erdos530/lower-middle-energy/NOTES.md`, §1, and its numerical
bound for 100 rows of length 10000. The window count giving the hypothesis is
proved in `ErdosSwarm/Erdos530RowWindows.lean`. The asymptotic formula
`s(A_k) = (1 + o(1)) √(kL)` remains a paper proof. The October 2026 sidon-palomar
report, Proposition 8.5, gives the related count for a fixed number of rows.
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

/-- The Lean-checked arithmetic bound for 100 rows of length 10000 in Theorem 1.
The window inequality is a hypothesis here. -/
theorem window_bound_100 (s : ℕ)
    (h : (s : ℝ) ≤ Real.sqrt (100 * 10000) + Real.sqrt (100 * s)) : s ≤ 1370 := by
  have hbound := window_bound 100 10000 s (by norm_num) (Nat.cast_nonneg _) h
  have hroot : Real.sqrt (100 * 10000) = 1000 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [hroot] at hbound
  norm_num at hbound
  have hrem : Real.sqrt 102500 < 321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hlt : (s : ℝ) < 1371 := by linarith only [hbound, hrem]
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

end ErdosSwarm.Erdos530Window
