import ErdosSwarm

/-! The sharp endpoint for the cap-five window and its explicit last witness. -/

open ErdosSwarm.Erdos28Windows

example (N : ℕ) : Feasible 0 5 N ↔ N < 70 := feasible_zero_five_iff N

example : Feasible 0 5 69 := (feasible_zero_five_iff 69).mpr (by decide)

example : ¬ Feasible 0 5 70 := fun h => (Nat.lt_irrefl 70) ((feasible_zero_five_iff 70).mp h)

example : ∀ n < 70, 1 ≤ cnt witness69 n ∧ cnt witness69 n ≤ 5 := witness69_cnt

example : cnt witness69 4 = 5 ∧ cnt witness69 69 = 4 ∧ cnt witness69 70 = 8 := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos28Windows.feasible_zero_five_sixtynine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feasible_zero_five_sixtynine

/-- info: 'ErdosSwarm.Erdos28Windows.not_feasible_zero_five_seventy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_feasible_zero_five_seventy

/-- info: 'ErdosSwarm.Erdos28Windows.feasible_zero_five_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feasible_zero_five_iff
