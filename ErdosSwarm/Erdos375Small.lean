import ErdosSwarm.Erdos375ScanLo
import ErdosSwarm.Erdos375ScanHi

/-!
# Erdős Problem 375 (Grimm's conjecture) for `n ≤ 100000`

FC `Erdos375.erdos_375` (research open) is `Erdos375Prop`: if `n ≥ 1` and `n + 1, …, n + k` are
all non-prime, there are distinct primes `p i ∣ n + i + 1`. This module proves it with
`n ≤ 100000` added, from the two kernel scans (`scan_lo`, `scan_hi`) and `scan_sound`. Nothing
is claimed for `n > 100000`.
-/

namespace ErdosSwarm.Erdos375Small

open ErdosSwarm.Erdos375Check

/-- FC `erdos_375` (`Erdos375Prop`, research open) for `n ≤ 100000`. -/
theorem erdos_375_le_100000 : ∀ n ≥ 1, n ≤ 100000 → ∀ k, (∀ i < k, ¬ (n + i + 1).Prime) →
    ∃ p : Fin k → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ n + i + 1 := by
  intro n hn hN
  by_cases h : n < 49999
  · exact scan_sound 49999 49999 1 scan_lo n hn h
  · exact scan_sound 100001 50002 49999 scan_hi n (by omega) (by omega)

end ErdosSwarm.Erdos375Small
