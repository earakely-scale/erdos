import ErdosSwarm.Erdos1205Upper

/-!
# Asymptotic upper bound for Erdős problem 1205

The harmonic estimate gives `F(x) ≤ log x + 2`. Once `log x ≥ 2 / ε`, the additive
constant is at most `ε * log x`.
-/

namespace ErdosSwarm.Erdos1205

open Filter

/-- The harmonic upper bound gives `F(x) ≤ (1 + ε) log x` for all sufficiently large `x`. -/
theorem eventually_F_le_one_add_mul_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in Filter.atTop,
      (_root_.Erdos1205.F x : ℝ) ≤ (1 + ε) * _root_.Erdos1205.erdos_1205.answer x := by
  have hlog : ∀ᶠ x : ℕ in atTop, 2 / ε ≤ Real.log x :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 / ε)
  filter_upwards [hlog] with x hx
  calc
    (_root_.Erdos1205.F x : ℝ) ≤ (harmonic x : ℝ) + 1 := F_le_harmonic_add_one x
    _ ≤ Real.log x + 2 := by linarith [harmonic_le_one_add_log x]
    _ ≤ (1 + ε) * Real.log x := by
      rw [add_mul, one_mul, mul_comm ε]
      exact add_le_add le_rfl ((div_le_iff₀ hε).mp hx)

end ErdosSwarm.Erdos1205
