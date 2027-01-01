import ErdosSwarm

/-! All interval lengths and absorption of the constant. -/

open ErdosSwarm.Erdos30 Filter

example (N : ℕ) : (Erdos30.h N : ℝ) ≤ Real.sqrt N +
    (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (1/4 : ℝ) + 1 := by
  simpa only [one_div] using h_le_sqrt_add_ramp N

example {c : ℝ} (hc : 2 * Real.sqrt 2 / 3 < c) :
    ∀ᶠ N : ℕ in atTop, (Erdos30.h N : ℝ) ≤
      Real.sqrt N + c * (N : ℝ) ^ (4⁻¹ : ℝ) :=
  eventually_h_le_sqrt_add_of_ramp hc

example : (Erdos30.h 0 : ℝ) ≤ 1 := by
  simpa using h_le_sqrt_add_ramp 0

example : ∀ᶠ N : ℕ in atTop, (Erdos30.h N : ℝ) ≤
    Real.sqrt N + 0.94281 * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  apply eventually_h_le_sqrt_add_of_ramp
  have h : Real.sqrt 2 < 1.414215 := by rw [Real.sqrt_lt] <;> norm_num
  linarith

#print axioms h_le_sqrt_add_ramp
#print axioms eventually_h_le_sqrt_add_of_ramp
