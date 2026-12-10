import ErdosSwarm

/-!
# Check: Erdős #934, the lower half of `erdos_934.variants.h_three_three`

FC states `h 3 3 = 23`. This checks the lower bound `23 ≤ h 3 3` from the explicit graph
`ErdosSwarm.Erdos934.g33` (`15` vertices, `22` edges, maximum degree `3`). The upper bound is not
proved, so nothing is added to `Results.lean`.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos934/h_three_three/CheckHThreeThree.lean`
-/

section Literal

open Erdos934

-- The FC statement, token for token as in FC 934.lean (not proved here).
example : Prop := h 3 3 = 23

-- `h` unfolded: the least `m` such that every graph with at least `m` edges and maximum degree
-- at most `d` has two edges at distance at least `t`.
example (t d : ℕ) : h t d = sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t} := rfl

-- The lower half.
example : 23 ≤ h 3 3 := ErdosSwarm.Erdos934.le_h_three_three

-- With the accepted general upper bound `h₃(d) ≤ 2d(1 + d + d²) + 1`, `23 ≤ h 3 3 ≤ 79`.
example : 23 ≤ h 3 3 ∧ h 3 3 ≤ 79 :=
  ⟨ErdosSwarm.Erdos934.le_h_three_three, ErdosSwarm.Erdos934.h_three_le 3⟩

-- The witness: `22` edges, maximum degree `3`, no two edges at distance `≥ 3`.
example : ErdosSwarm.Erdos934.edges33.length = 22 := rfl
example : ErdosSwarm.Erdos934.g33.edgeSet.ncard = 22 := ErdosSwarm.Erdos934.g33_ncard_edgeSet
example (v : Fin 15) : (ErdosSwarm.Erdos934.g33.neighborSet v).ncard ≤ 3 :=
  ErdosSwarm.Erdos934.g33_ncard_neighborSet_le v
example : ¬ HasFarEdges ErdosSwarm.Erdos934.g33 3 := ErdosSwarm.Erdos934.g33_not_hasFarEdges

-- Spot checks of the edge list.
example : ErdosSwarm.Erdos934.g33.Adj 0 1 := by decide
example : ErdosSwarm.Erdos934.g33.Adj 13 11 := by decide
example : ¬ ErdosSwarm.Erdos934.g33.Adj 0 4 := by decide
-- Vertex `0` has degree `3` and vertex `8` has degree `2`.
example : (Finset.univ.filter fun w => ErdosSwarm.Erdos934.g33.Adj 0 w).card = 3 := by decide
example : (Finset.univ.filter fun w => ErdosSwarm.Erdos934.g33.Adj 8 w).card = 2 := by decide

end Literal

/-- info: 'ErdosSwarm.Erdos934.le_h_three_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.le_h_three_three

/-- info: 'ErdosSwarm.Erdos934.g33_not_hasFarEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.g33_not_hasFarEdges
