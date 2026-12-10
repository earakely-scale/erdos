import ErdosSwarm

/-! # Exact small-degree thresholds for the far-edge problem -/

open Erdos934 ErdosSwarm.Erdos934

example : ∀ t, h t 0 = 1 := h_degree_zero
example : ∀ t, 1 ≤ t → h t 1 = 2 := h_degree_one

example : h 0 0 = 1 := h_degree_zero 0
example : h 3 0 = 1 := h_degree_zero 3
example : h 2 1 = 2 := h_degree_one 2 (by decide)
example : h 5 1 = 2 := h_degree_one 5 (by decide)

/-- info: 'ErdosSwarm.Erdos934.h_degree_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_degree_zero

/-- info: 'ErdosSwarm.Erdos934.h_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_degree_one
