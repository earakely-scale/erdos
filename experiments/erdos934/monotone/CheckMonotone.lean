import ErdosSwarm

/-! # Monotonicity of the far-edge threshold in the distance and the degree -/

open Erdos934 ErdosSwarm.Erdos934

example : ∀ t d, h t d ≤ h (t + 1) d := h_le_h_succ_dist
example : ∀ t d, h t d ≤ h t (d + 1) := h_le_h_succ_degree
example (d : ℕ) : Monotone fun t => h t d := h_monotone_dist d
example (t : ℕ) : Monotone (h t) := h_monotone_degree t

/-- From `h 1 3 = 4`. -/
example : 4 ≤ h 2 3 :=
  (h_one (d := 3) (by decide)).symm.le.trans (h_le_h_succ_dist 1 3)

/-- From `71 ≤ h 3 4`, raising the distance. -/
example : 71 ≤ h 4 4 := le_h_three_four.trans (h_le_h_succ_dist 3 4)

/-- From `71 ≤ h 3 4`, raising the degree. -/
example : 71 ≤ h 3 5 := le_h_three_four.trans (h_le_h_succ_degree 3 4)

/-- info: 'ErdosSwarm.Erdos934.h_monotone_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_monotone_dist

/-- info: 'ErdosSwarm.Erdos934.h_monotone_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_monotone_degree
