import ErdosSwarm.Erdos375Check

/-!
# Erdős Problem 375 for small `n`: the scan for `1 ≤ n < 49999`

`decide +kernel` runs `scan` from `q = 1` up to `49999` (a prime), window by window.
-/

namespace ErdosSwarm.Erdos375Check

theorem scan_lo : scan 49999 49999 1 = true := by
  decide +kernel

end ErdosSwarm.Erdos375Check
