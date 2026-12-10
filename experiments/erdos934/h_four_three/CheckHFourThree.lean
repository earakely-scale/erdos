import ErdosSwarm

/-!
# Bounds on the distance-four, degree-three threshold in Erdős Problem 934

The 39-edge cubic witness supplies the lower bound. The general edge-growth estimate gives
the upper bound `2 * (1 + 2 + 4 + 8 + 16) = 62`.
-/

open Erdos934
open ErdosSwarm.Erdos934

example : 40 ≤ h 4 3 := le_h_four_three

example : 40 ≤ h 4 3 ∧ h 4 3 ≤ 62 := by
  refine ⟨le_h_four_three, ?_⟩
  simpa [Finset.sum_range_succ] using h_le_two_mul_geom_sum 4 3 (by decide)

example (v : Fin 26) : (g43.neighborSet v).ncard = 3 := g43_ncard_neighborSet v
example : g43.edgeSet.ncard = 39 := g43_ncard_edgeSet
example : ¬ HasFarEdges g43 4 := g43_not_hasFarEdges

/-- info: 'ErdosSwarm.Erdos934.le_h_four_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.le_h_four_three
