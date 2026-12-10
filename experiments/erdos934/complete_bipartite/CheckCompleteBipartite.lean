import ErdosSwarm

/-! # The complete bipartite lower bound for Erdős Problem 934 -/

open ErdosSwarm.Erdos934

example : ∀ t d : ℕ, 2 ≤ t → d ^ 2 + 1 ≤ Erdos934.h t d := sq_add_one_le_h_of_two_le

example : 10 ≤ Erdos934.h 2 3 := sq_add_one_le_h_of_two_le 2 3 (by decide)
example : 50 ≤ Erdos934.h 3 7 := sq_add_one_le_h_of_two_le 3 7 (by decide)

/-- info: 'ErdosSwarm.Erdos934.sq_add_one_le_h_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.sq_add_one_le_h_of_two_le
