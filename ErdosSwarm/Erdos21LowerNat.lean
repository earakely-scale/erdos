import ErdosSwarm.Erdos21Lower

/-!
# The Erdős–Lovász lower bound over the natural numbers

Clearing the denominator in `ErdosSwarm.Erdos21.Lower.lower` gives an integer inequality
for the minimum size of an Erdős–Lovász family of order `n`.
-/

namespace ErdosSwarm.Erdos21.Lower

/-- The Erdős–Lovász lower bound in `ℕ`: `8n ≤ 3 f(n) + 9`. -/
theorem eight_mul_le_three_mul_f_add_nine (n : ℕ) : 8 * n ≤ 3 * Erdos21.f n + 9 := by
  have h : (8 : ℝ) * n ≤ 3 * Erdos21.f n + 9 := by linarith [lower n]
  exact_mod_cast h

end ErdosSwarm.Erdos21.Lower
