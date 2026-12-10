import ErdosSwarm

/-! # The degree-two formula for Erdős Problem 934, including the first and third distances -/

open Erdos934 ErdosSwarm.Erdos934

example : ∀ t : ℕ, 1 ≤ t → h t 2 = 2 * t + 2 := h_degree_two

example : h 3 2 = 8 := h_degree_two 3 (by decide)
example : h 1 2 = 4 := h_degree_two 1 (by decide)

/-- info: 'ErdosSwarm.Erdos934.h_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_degree_two
