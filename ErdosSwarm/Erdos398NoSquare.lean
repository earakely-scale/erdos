import ErdosSwarm.Erdos398Small

/-!
# Brocard's problem on the interval from 8 to 2000

`Erdos398Small.sq_iff_of_le` classifies the solutions of `n! + 1 = m²` up to 2000.
All three solutions have `n < 8`.
-/

namespace ErdosSwarm.Erdos398Small

open Nat

/-- For `8 ≤ n ≤ 2000`, `n! + 1` is not a perfect square. -/
theorem not_isSquare_factorial_add_one {n : ℕ} (h8 : 8 ≤ n) (hN : n ≤ 2000) :
    ¬ IsSquare (n ! + 1) := by
  rw [isSquare_iff_exists_sq, sq_iff_of_le n hN]
  omega

end ErdosSwarm.Erdos398Small
