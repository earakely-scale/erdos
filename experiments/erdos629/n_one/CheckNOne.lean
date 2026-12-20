import ErdosSwarm

/-! Check the first value, monotonicity, and strict increase from list size one to two. -/

example : Erdos629.n 1 = 2 := ErdosSwarm.Erdos629NOne.n_one_eq

example : Monotone Erdos629.n := ErdosSwarm.Erdos629NOne.monotone_n

example : Erdos629.n 1 < Erdos629.n 2 := by
  rw [ErdosSwarm.Erdos629NOne.n_one_eq, ErdosSwarm.Erdos629.n_two_eq]
  norm_num
