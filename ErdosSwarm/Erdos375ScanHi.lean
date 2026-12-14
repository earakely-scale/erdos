import ErdosSwarm.Erdos375Check

/-!
# Erdős Problem 375 for small `n`: the scan for `49999 ≤ n ≤ 100000`

`decide +kernel` runs `scan` from `q = 49999` (a prime) up to `100001`, window by window.
-/

namespace ErdosSwarm.Erdos375Check

theorem scan_hi : scan 100001 50002 49999 = true := by
  decide +kernel

end ErdosSwarm.Erdos375Check
