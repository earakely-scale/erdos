import FormalConjectures.ErdosProblems.«1184»

/-!
# The upper bound for Erdős #1184 when `2 ≤ α`

In this range the counting bound `f n k ≤ k` gives the upper estimate in
`Erdos1184.erdos_1184.variants.upper` for every `n`. The term `k / Real.log k` makes
the inequality strict even at `α = 2`.
-/

open Erdos1184

namespace ErdosSwarm.Erdos1184

/-- For exponents at least two, the upper estimate holds for every starting point `n`. -/
theorem upper_of_two_le (α : ℝ) (hα : 2 ≤ α) (k n : ℕ) (hk : 2 ≤ k) :
    (f n k : ℝ) < k * (α - 1) + k / Real.log k := by
  have hk_one : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
  have hk_pos := zero_lt_one.trans hk_one
  calc
    (f n k : ℝ) ≤ k := by exact_mod_cast f_le n k
    _ ≤ k * (α - 1) := le_mul_of_one_le_right hk_pos.le (by linarith)
    _ < k * (α - 1) + k / Real.log k :=
      lt_add_of_pos_right _ (div_pos hk_pos (Real.log_pos hk_one))

end ErdosSwarm.Erdos1184
