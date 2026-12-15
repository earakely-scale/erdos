import ErdosSwarm.Erdos835Clique
import ErdosSwarm.Erdos835SumColoring

/-!
# Chromatic bounds for Johnson graphs

The `k`-subsets of a fixed `(k + 1)`-set form a clique in `J(n, k)`. Coloring each
vertex by its element sum modulo `n` gives the upper bound.
-/

namespace ErdosSwarm.Erdos835Bounds

open SimpleGraph

/-- For `0 < k < n`, `k + 1 ≤ χ(J(n, k)) ≤ n`. -/
theorem succ_le_chromaticNumber_le (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (k : ℕ∞) + 1 ≤ J(n, k).chromaticNumber ∧ J(n, k).chromaticNumber ≤ n := by
  constructor
  · refine le_of_not_gt fun h ↦ ?_
    exact Erdos835Clique.not_cliqueFree n k hk hkn
      (cliqueFree_of_chromaticNumber_lt (by simpa using h))
  · exact (Erdos835SumColoring.colorable n k (hk.trans hkn)).chromaticNumber_le

end ErdosSwarm.Erdos835Bounds
