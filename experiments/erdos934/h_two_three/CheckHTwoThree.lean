import ErdosSwarm

/-!
# Check: Erdős #934, the lower bound `11 ≤ h 2 3`

This checks `11 ≤ h 2 3` from the explicit graph `ErdosSwarm.Erdos934.g23` (`7` vertices,
`10` edges, maximum degree `3`, no induced `2K₂`). With the accepted general upper bound
`h_le_two_mul_geom_sum 2 3` it gives `11 ≤ h 2 3 ≤ 14`. Whether `11` is sharp is not checked, so
nothing is added to `Results.lean`.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos934/h_two_three/CheckHTwoThree.lean`
-/

section Literal

open Erdos934

-- `h` unfolded: the least `m` such that every graph with at least `m` edges and maximum degree
-- at most `d` has two edges at distance at least `t`.
example (t d : ℕ) : h t d = sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t} := rfl

-- The lower bound.
example : 11 ≤ h 2 3 := ErdosSwarm.Erdos934.le_h_two_three

-- With the accepted upper bound `h t d ≤ 2 * ∑ j < t + 1, (d - 1) ^ j`, here `2 * (1 + 2 + 4)`.
example : 11 ≤ h 2 3 ∧ h 2 3 ≤ 14 := by
  refine ⟨ErdosSwarm.Erdos934.le_h_two_three, ?_⟩
  simpa [Finset.sum_range_succ] using ErdosSwarm.Erdos934.h_le_two_mul_geom_sum 2 3 (by decide)

-- The witness: `10` edges, maximum degree `3`, no two edges at distance `≥ 2`.
example : ErdosSwarm.Erdos934.edges23.length = 10 := rfl
example : ErdosSwarm.Erdos934.g23.edgeSet.ncard = 10 := ErdosSwarm.Erdos934.g23_ncard_edgeSet
example (v : Fin 7) : (ErdosSwarm.Erdos934.g23.neighborSet v).ncard ≤ 3 :=
  ErdosSwarm.Erdos934.g23_ncard_neighborSet_le v
example : ¬ HasFarEdges ErdosSwarm.Erdos934.g23 2 := ErdosSwarm.Erdos934.g23_not_hasFarEdges

-- Spot checks of the edge list.
example : ErdosSwarm.Erdos934.g23.Adj 0 1 := by decide
example : ErdosSwarm.Erdos934.g23.Adj 6 5 := by decide
example : ¬ ErdosSwarm.Erdos934.g23.Adj 0 4 := by decide
-- Vertex `0` has degree `3` and vertex `6` has degree `2`.
example : (Finset.univ.filter fun w => ErdosSwarm.Erdos934.g23.Adj 0 w).card = 3 := by decide
example : (Finset.univ.filter fun w => ErdosSwarm.Erdos934.g23.Adj 6 w).card = 2 := by decide

end Literal

/-- info: 'ErdosSwarm.Erdos934.le_h_two_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.le_h_two_three

/-- info: 'ErdosSwarm.Erdos934.g23_not_hasFarEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.g23_not_hasFarEdges
