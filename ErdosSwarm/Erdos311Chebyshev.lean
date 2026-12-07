import ErdosSwarm.Erdos311
import Mathlib.NumberTheory.Chebyshev

/-!
# Exponential lower bounds for Erdős Problem 311

Since `ψ(N)` is the logarithm of the least common multiple of `1, …, N`,
an upper bound on `ψ(N)` gives a lower bound on `δ(N)` through `delta_ge_inv_lcm`.
-/

namespace ErdosSwarm.Erdos311

open Filter

private theorem exp_neg_le_delta_of_psi_le {N : ℕ} {c : ℝ}
    (hψ : Chebyshev.psi N ≤ c * N) :
    Real.exp (-c * N) ≤ _root_.Erdos311.delta N := by
  calc
    Real.exp (-c * N) ≤ Real.exp (-Chebyshev.psi N) := by
      rw [neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg hψ)
    _ = 1 / (Nat.lcmUpto N : ℝ) := by
      rw [Real.exp_neg, Chebyshev.psi_eq_log_lcmUpto,
        Real.exp_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos N)), one_div]
    _ ≤ _ := delta_ge_inv_lcm N

/-- Chebyshev's uniform linear bound on `ψ` gives an explicit lower bound for every `N`. -/
theorem exp_neg_le_delta (N : ℕ) :
    Real.exp (-(Real.log 4 + 4) * N) ≤ _root_.Erdos311.delta N :=
  exp_neg_le_delta_of_psi_le (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N))

/-- The asymptotic upper bound on `ψ` implies the Formal Conjectures lower bound for `δ`. -/
theorem delta_ge_exp_of_psi
    (hψ : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, Chebyshev.psi N ≤ (1 + ε) * N) :
    type_of% @_root_.Erdos311.delta_ge_exp := by
  intro ε hε
  exact (hψ ε hε).mono fun _ hN => exp_neg_le_delta_of_psi_le hN

end ErdosSwarm.Erdos311
