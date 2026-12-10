import ErdosSwarm

/-! Checks for the range `2 ≤ α` of the Erdős #1184 upper bound. -/

open Erdos1184

example : ∀ α : ℝ, 2 ≤ α → ∀ (k n : ℕ), 2 ≤ k →
    (n : ℝ) ≤ (k : ℝ) ^ α - k → (f n k : ℝ) < k * (α - 1) + k / Real.log k :=
  fun α hα k n hk _ => ErdosSwarm.Erdos1184.upper_of_two_le α hα k n hk

example (n : ℕ) : (f n 2 : ℝ) < 2 + 2 / Real.log 2 := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
    ErdosSwarm.Erdos1184.upper_of_two_le 2 le_rfl 2 n le_rfl

/--
info: 'ErdosSwarm.Erdos1184.upper_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1184.upper_of_two_le
