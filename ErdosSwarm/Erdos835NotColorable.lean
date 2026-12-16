import ErdosSwarm.Erdos835Bounds

/-!
# Colourings of Johnson graphs

For `0 < k < n`, the clique bound in `succ_le_chromaticNumber_le` forces every
proper colouring of `J(n, k)` to use at least `k + 1` colours.
-/

namespace ErdosSwarm.Erdos835Bounds

open SimpleGraph

/-- For `0 < k < n`, the Johnson graph `J(n, k)` is not `k`-colourable. -/
theorem not_colorable_self (n k : ℕ) (hk : 0 < k) (hkn : k < n) : ¬ J(n, k).Colorable k := by
  intro hc
  have h := (succ_le_chromaticNumber_le n k hk hkn).1.trans hc.chromaticNumber_le
  exact Nat.not_succ_le_self k (by exact_mod_cast h)

end ErdosSwarm.Erdos835Bounds
