import ErdosSwarm

/-! Check the bounds on `h`, the density of its zero level set, and three exact counts. -/

open ErdosSwarm.Erdos942

example (n : ℕ) : 1 ≤ Erdos942.erdos_942.h n := one_le_h n

example (n : ℕ) : Erdos942.erdos_942.h n ≤ 2 * n + 1 := h_le n

example : {n | Erdos942.erdos_942.h n = 0}.HasDensity 0 := hasDensity_h_eq_zero

example : Erdos942.erdos_942.h 0 = 1 := by decide +kernel
example : Erdos942.erdos_942.h 2 = 2 := by decide +kernel
example : Erdos942.erdos_942.h 5 = 3 := by decide +kernel

#print axioms ErdosSwarm.Erdos942.one_le_h
#print axioms ErdosSwarm.Erdos942.h_le
#print axioms ErdosSwarm.Erdos942.hasDensity_h_eq_zero
