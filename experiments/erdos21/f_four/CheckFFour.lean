import ErdosSwarm

/-! Check the nine-member upper bound for Erdős #21 through the root import. -/

example : Erdos21.f 4 ≤ 9 := ErdosSwarm.Erdos21.f_four_le

#print axioms ErdosSwarm.Erdos21.f_four_le
