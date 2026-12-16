import ErdosSwarm.Erdos962Tao

/-!
# The integer square root bound for Erdős #962

Tao's bound `k n ^ 2 ≤ n` gives an upper bound on `k n` by the integer square root of `n`.
-/

namespace ErdosSwarm.Erdos962

open _root_.Erdos962

/-- `k n ≤ ⌊√n⌋` in natural numbers. -/
theorem k_le_natSqrt (n : ℕ) : k n ≤ Nat.sqrt n :=
  Nat.le_sqrt'.2 (k_sq_le n)

end ErdosSwarm.Erdos962
