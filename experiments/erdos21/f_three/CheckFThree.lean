import ErdosSwarm

/-! Check the six-line upper bound for Erdős #21 through the root import. -/

example : Erdos21.f 3 ≤ 6 := ErdosSwarm.Erdos21.f_three_le

#print axioms ErdosSwarm.Erdos21.f_three_le
