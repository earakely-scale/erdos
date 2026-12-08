import ErdosSwarm

/-! Check the first two Erdős–Lovász family sizes through the root import. -/

open ErdosSwarm.Erdos21

example : Erdos21.f 1 = 1 := f_one

example : Erdos21.f 2 = 3 := f_two

#print axioms f_one
#print axioms f_two
