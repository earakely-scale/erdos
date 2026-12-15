import ErdosSwarm.Erdos835Clique
import ErdosSwarm.Erdos835SumColoring

/-!
# The chromatic number of the Johnson graph on the `k`-subsets of a `(k + 1)`-set

Deleting each point gives a clique of size `k + 1`. The element-sum coloring uses
`k + 1` colors, attaining the clique lower bound.
-/

namespace ErdosSwarm.Erdos835SuccSelf

open SimpleGraph

/-- `J(k + 1, k)` has chromatic number exactly `k + 1`. -/
theorem chromaticNumber_succ_self (k : ℕ) (hk : 0 < k) :
    J(k + 1, k).chromaticNumber = k + 1 := by
  apply le_antisymm
  · simpa using (Erdos835SumColoring.colorable (k + 1) k (Nat.succ_pos k)).chromaticNumber_le
  · have hclique := Erdos835Clique.not_cliqueFree (k + 1) k hk (Nat.lt_succ_self k)
    exact le_of_not_gt fun h ↦ hclique (cliqueFree_of_chromaticNumber_lt (by simpa using h))

end ErdosSwarm.Erdos835SuccSelf
