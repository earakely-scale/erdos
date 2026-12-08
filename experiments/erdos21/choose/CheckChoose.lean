import ErdosSwarm

/-! Specializations of the Erdős–Lovász binomial bound at orders one and three. -/

example : Erdos21.f 1 ≤ 1 := ErdosSwarm.Erdos21.f_le_choose 1 (by decide)

example : Erdos21.f 3 ≤ 10 := ErdosSwarm.Erdos21.f_le_choose 3 (by norm_num)

#print axioms ErdosSwarm.Erdos21.isErdosLovaszFamily_powersetCard
#print axioms ErdosSwarm.Erdos21.f_le_choose
