import ErdosSwarm

/-! # The degree-two instances of the distance-one and distance-two thresholds -/

open Erdos934 ErdosSwarm.Erdos934

example : h 1 2 = 4 := h_one_degree_two
example : h 2 2 = 6 := h_two_degree_two

example : h 1 2 ≠ 2 + 1 := by norm_num [h_one_degree_two]
example : 4 * h 2 2 = 5 * 2 ^ 2 + 4 := by norm_num [h_two_degree_two]

/-- info: 'ErdosSwarm.Erdos934.h_one_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_one_degree_two

/-- info: 'ErdosSwarm.Erdos934.h_two_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_two_degree_two
