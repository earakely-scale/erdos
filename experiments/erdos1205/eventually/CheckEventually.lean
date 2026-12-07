import ErdosSwarm

/-! Check the eventual upper bound for Erdős problem 1205 and its specialization to `ε = 1`. -/

open Filter

example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in Filter.atTop,
      (_root_.Erdos1205.F x : ℝ) ≤ (1 + ε) * _root_.Erdos1205.erdos_1205.answer x :=
  ErdosSwarm.Erdos1205.eventually_F_le_one_add_mul_log hε

example : ∀ᶠ x : ℕ in atTop, (Erdos1205.F x : ℝ) ≤ 2 * Real.log x := by
  simpa only [Erdos1205.erdos_1205.answer, one_add_one_eq_two] using
    ErdosSwarm.Erdos1205.eventually_F_le_one_add_mul_log (ε := 1) zero_lt_one

#print axioms ErdosSwarm.Erdos1205.eventually_F_le_one_add_mul_log
