import ErdosSwarm.Erdos1094Small

/-!
# The bound on the second coordinate in Erdős problem 1094

Every pair in the classification of exceptions through `n = 1000` has `k ≤ 28`.
-/

namespace ErdosSwarm.Erdos1094LargeK

open Erdos1094Small

/-- For `n ≤ 1000` and `28 < k ≤ n / 2`, the least prime factor of `n.choose k`
is at most `max (n / k) k`. -/
theorem minFac_le_of_28_lt {n k : ℕ} (hn : n ≤ 1000) (hk : 28 < k) (hkn : 2 * k ≤ n) :
    (n.choose k).minFac ≤ max (n / k) k := by
  apply le_of_not_gt
  intro h
  have hmem := (iff_mem_exceptions hn).mp ⟨by omega, hkn, h⟩
  have hmax : ∀ p ∈ exceptions, p.2 ≤ 28 := by decide
  exact (not_le_of_gt hk) (hmax (n, k) hmem)

end ErdosSwarm.Erdos1094LargeK
