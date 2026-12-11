import ErdosSwarm

/-!
# Bounds on the distance-seven, degree-three threshold in Erdős Problem 934

The 183-edge graph `GP(61,11)` gives the lower bound of 184. The edge-growth estimate
gives the upper bound of 510.
-/

open Erdos934
open ErdosSwarm.Erdos934

example : 184 ≤ Erdos934.h 7 3 := le_h_seven_three

example : 184 ≤ h 7 3 ∧ h 7 3 ≤ 510 := by
  refine ⟨le_h_seven_three, ?_⟩
  simpa [Finset.sum_range_succ] using h_le_two_mul_geom_sum 7 3 (by decide)

example (v : Fin 122) : (g73.neighborSet v).ncard = 3 := g73_ncard_neighborSet v
example : g73.edgeSet.ncard = 183 := g73_ncard_edgeSet
example : ¬ HasFarEdges g73 7 := g73_not_hasFarEdges

/-- An outer edge through index zero, a spoke, and an inner edge crossing index zero. -/
example : g73.Adj 60 0 ∧ g73.Adj 5 66 ∧ g73.Adj 117 67 := by decide

/-- info: 'ErdosSwarm.Erdos934.le_h_seven_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.le_h_seven_three
