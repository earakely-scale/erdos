import ErdosSwarm

/-! Erdős #530, 93/100 row: the final theorem with no hypotheses, and its axioms. -/

open ErdosSwarm.Erdos530Gap93

example : EdgeRows := Final93.edge_rows

example : ∀ n ∈ EdgeCenters.lengths, EdgeCenters.LengthRows n := Final93.lengthRows_all

example : ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N :=
  Final93.visible_gap_93

/-- info: 'ErdosSwarm.Erdos530Gap93.Final93.visible_gap_93' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Final93.visible_gap_93

/-- info: 'ErdosSwarm.Erdos530Gap93.Final93.edge_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Final93.edge_rows
