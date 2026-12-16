import ErdosSwarm.Erdos1094Small

/-!
# Erdős problem 1094 for `285 ≤ n ≤ 1000`

`iff_mem_exceptions` classifies all exceptional pairs through `n = 1000`.
Every pair in its list has first coordinate at most `284`.
-/

namespace ErdosSwarm.Erdos1094Small

/-- For `284 < n ≤ 1000`, every admissible `k` satisfies
`(n.choose k).minFac ≤ max (n / k) k`. -/
theorem minFac_le_of_284_lt {n k : ℕ} (h1 : 284 < n) (h2 : n ≤ 1000) (hk : 0 < k)
    (hkn : 2 * k ≤ n) : (n.choose k).minFac ≤ max (n / k) k := by
  apply le_of_not_gt
  intro h
  have hmem := (iff_mem_exceptions h2).mp ⟨hk, hkn, h⟩
  have hmax : ∀ p ∈ exceptions, p.1 ≤ 284 := by decide
  exact (not_le_of_gt h1) (hmax (n, k) hmem)

end ErdosSwarm.Erdos1094Small
