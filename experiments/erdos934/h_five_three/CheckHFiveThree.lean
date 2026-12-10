import ErdosSwarm

/-!
# Bounds on the distance-five, degree-three threshold in Erdős Problem 934

The generalized Petersen graph `GP(25,7)` (cubic, 75 edges) supplies the lower bound. The
general edge-growth estimate gives the upper bound `2 * (1 + 2 + 4 + 8 + 16 + 32) = 126`.
-/

open Erdos934
open ErdosSwarm.Erdos934

example : 76 ≤ h 5 3 := le_h_five_three

example : 76 ≤ h 5 3 ∧ h 5 3 ≤ 126 := by
  refine ⟨le_h_five_three, ?_⟩
  simpa [Finset.sum_range_succ] using h_le_two_mul_geom_sum 5 3 (by decide)

example (v : Fin 50) : (g53.neighborSet v).ncard = 3 := g53_ncard_neighborSet v
example : g53.edgeSet.ncard = 75 := g53_ncard_edgeSet
example : ¬ HasFarEdges g53 5 := g53_not_hasFarEdges

/-- The table contains the outer edge `3 – 4`, the spoke `3 – 28` and the inner edge
`43 – 25` (inner index `18 + 7 ≡ 0 mod 25`). -/
example : g53.Adj 3 4 ∧ g53.Adj 3 28 ∧ g53.Adj 43 25 := by decide

/-- info: 'ErdosSwarm.Erdos934.le_h_five_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.le_h_five_three
