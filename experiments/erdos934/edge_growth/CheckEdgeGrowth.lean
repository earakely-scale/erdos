import ErdosSwarm

/-!
# Checks for the edge-growth bound in Erdős Problem 934

The degree-four example combines the bound with the odd graph on 35 vertices.
-/

open Erdos934
open ErdosSwarm.Erdos934

example : ∀ t d : ℕ, 1 ≤ t →
    h t d ≤ 2 * ∑ j ∈ Finset.range (t + 1), (d - 1) ^ j :=
  h_le_two_mul_geom_sum

example {n t d : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hfar : ¬ HasFarEdges G t) :
    G.edgeSet.ncard < 2 * ∑ j ∈ Finset.range (t + 1), (d - 1) ^ j :=
  ncard_edgeSet_lt_two_mul_geom_sum G hdeg hfar

example : h 3 3 ≤ 30 := by
  simpa [Finset.sum_range_succ] using h_le_two_mul_geom_sum 3 3 (by decide)

example : 71 ≤ h 3 4 ∧ h 3 4 ≤ 80 := by
  refine ⟨le_h_three_four, ?_⟩
  simpa [Finset.sum_range_succ] using h_le_two_mul_geom_sum 3 4 (by decide)

example (t : ℕ) (ht : 1 ≤ t) : h t 1 ≤ 2 := by
  simpa [geom_sum_succ] using h_le_two_mul_geom_sum t 1 ht

example (d : ℕ) (hd : 1 ≤ d) : h 1 d ≤ 2 * d := by
  simpa only [show 1 + 1 = 2 by rfl, geom_sum_two, Nat.sub_add_cancel hd] using
    h_le_two_mul_geom_sum 1 d (by decide)

example (t : ℕ) (ht : 1 ≤ t) : h t 2 ≤ 2 * (t + 1) := by
  simpa using h_le_two_mul_geom_sum t 2 ht

/--
info: 'ErdosSwarm.Erdos934.ncard_edgeSet_lt_two_mul_geom_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.ncard_edgeSet_lt_two_mul_geom_sum

/--
info: 'ErdosSwarm.Erdos934.h_le_two_mul_geom_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_le_two_mul_geom_sum
