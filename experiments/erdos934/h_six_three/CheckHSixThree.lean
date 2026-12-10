import ErdosSwarm

/-!
# Bounds on the distance-six, degree-three threshold in Erdős Problem 934

The generalized Petersen graph `GP(41,9)` (cubic, 123 edges) supplies the lower bound. The
general edge-growth estimate gives the upper bound `2 * (1 + 2 + 4 + 8 + 16 + 32 + 64) = 254`.
-/

open Erdos934
open ErdosSwarm.Erdos934

example : 124 ≤ h 6 3 := le_h_six_three

example : 124 ≤ h 6 3 ∧ h 6 3 ≤ 254 := by
  refine ⟨le_h_six_three, ?_⟩
  simpa [Finset.sum_range_succ] using h_le_two_mul_geom_sum 6 3 (by decide)

example (v : Fin 82) : (g63.neighborSet v).ncard = 3 := g63_ncard_neighborSet v
example : g63.edgeSet.ncard = 123 := g63_ncard_edgeSet
example : ¬ HasFarEdges g63 6 := g63_not_hasFarEdges

/-- The table contains the outer edge `40 – 0`, the spoke `5 – 46` and the inner edge
`75 – 43` (inner index `34 + 9 ≡ 2 mod 41`). -/
example : g63.Adj 40 0 ∧ g63.Adj 5 46 ∧ g63.Adj 75 43 := by decide

/-- info: 'ErdosSwarm.Erdos934.le_h_six_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.le_h_six_three
