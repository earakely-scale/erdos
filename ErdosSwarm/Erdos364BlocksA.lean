import ErdosSwarm.Erdos364Check

/-!
# Erdős Problem 364 for small `n`: kernel blocks 0–4

Block `i` runs `good36` on `2778 i ≤ q < 2778 (i + 1)` by `decide +kernel`.
-/

namespace ErdosSwarm.Erdos364BlocksA

open ErdosSwarm.Erdos364Check

theorem block0 : (List.range' 0 2778).all good36 = true := by decide +kernel

theorem block1 : (List.range' 2778 2778).all good36 = true := by decide +kernel

theorem block2 : (List.range' 5556 2778).all good36 = true := by decide +kernel

theorem block3 : (List.range' 8334 2778).all good36 = true := by decide +kernel

theorem block4 : (List.range' 11112 2778).all good36 = true := by decide +kernel

end ErdosSwarm.Erdos364BlocksA
