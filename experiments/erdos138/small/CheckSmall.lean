import ErdosSwarm

/-! Verify the first two van der Waerden numbers through the project root. -/

open Erdos138

example : W 1 = 1 := ErdosSwarm.Results.erdos_138_monoAPNumber_two_one

example : W 2 = 3 := ErdosSwarm.Results.erdos_138_monoAPNumber_two_two

/-- info: 'ErdosSwarm.Results.erdos_138_monoAPNumber_two_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_138_monoAPNumber_two_one

/-- info: 'ErdosSwarm.Results.erdos_138_monoAPNumber_two_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_138_monoAPNumber_two_two
