import ErdosSwarm

/-! Check the six public bounds and values for Erdős #186 and a four-element witness. -/

example : Monotone Erdos186.F := ErdosSwarm.Erdos186Mono.monotone_F

example (N : ℕ) : Erdos186.F N ≤ N := ErdosSwarm.Erdos186Mono.F_le_id N

example : Filter.Tendsto Erdos186.F Filter.atTop Filter.atTop :=
  ErdosSwarm.Erdos186Mono.tendsto_F_atTop

example : Erdos186.F 5 = 4 := ErdosSwarm.Erdos186Mono.F_five_eq_four

example : Erdos186.F 9 = 4 := ErdosSwarm.Erdos186Mono.F_nine_eq_four

example {N : ℕ} (h5 : 5 ≤ N) (h9 : N ≤ 9) : Erdos186.F N = 4 :=
  ErdosSwarm.Erdos186Mono.F_eq_four_of_le h5 h9

example : Erdos186.NonAveraging {1, 2, 4, 5} := by decide
