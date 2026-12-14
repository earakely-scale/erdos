import ErdosSwarm.Erdos364Check

/-!
# Erdős Problem 364 for small `n`: kernel blocks 5–9

Block `i` runs `good36` on `2778 i ≤ q < 2778 (i + 1)` by `decide +kernel`.
-/

namespace ErdosSwarm.Erdos364BlocksB

open ErdosSwarm.Erdos364Check

theorem block5 : (List.range' 13890 2778).all good36 = true := by decide +kernel

theorem block6 : (List.range' 16668 2778).all good36 = true := by decide +kernel

theorem block7 : (List.range' 19446 2778).all good36 = true := by decide +kernel

theorem block8 : (List.range' 22224 2778).all good36 = true := by decide +kernel

theorem block9 : (List.range' 25002 2778).all good36 = true := by decide +kernel

end ErdosSwarm.Erdos364BlocksB
