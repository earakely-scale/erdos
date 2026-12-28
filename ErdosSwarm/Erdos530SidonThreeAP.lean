import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Three-term arithmetic progressions and Sidon sets (Erdős Problem 530)

The endpoints sum to twice the middle term, giving two distinct pairs
with the same sum when the step is positive.
-/

namespace ErdosSwarm

/-- A three-term arithmetic progression with positive step cannot be Sidon. -/
theorem not_isSidon_three_ap (a d : ℕ) (hd : 0 < d) :
    ¬ IsSidon ({a, a + d, a + 2 * d} : Set ℕ) := by
  intro h
  have heq : a + (a + 2 * d) = (a + d) + (a + d) := by omega
  have hpair := h a (by simp) (a + d) (by simp) (a + 2 * d) (by simp) (a + d) (by simp) heq
  omega

end ErdosSwarm
