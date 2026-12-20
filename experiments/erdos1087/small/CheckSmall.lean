import ErdosSwarm

/-! Check the counting bound and its small cases through the root import. -/

example (n : ℕ) : Erdos1087.f n ≤ n.choose 4 :=
  ErdosSwarm.Erdos1087Small.f_le_choose_four n

example {n : ℕ} (hn : n < 4) : Erdos1087.f n = 0 :=
  ErdosSwarm.Erdos1087Small.f_eq_zero_of_lt_four hn

example : Erdos1087.f 3 = 0 :=
  ErdosSwarm.Erdos1087Small.f_eq_zero_of_lt_four (by norm_num)
