import ErdosSwarm

/-!
# Check: Erdős #934, `30 ≤ h 2 5 ≤ 42`

The lower bound comes from the explicit graph `ErdosSwarm.Erdos934.g25` (`12` vertices, `29`
edges, maximum degree `5`, no induced `2K₂`). The upper bound is the accepted edge-growth estimate
`h_le_two_mul_geom_sum 2 5`, which gives `2 * (1 + 4 + 16) = 42`. Nothing is added to
`Results.lean`.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos934/h_two_five/CheckHTwoFive.lean`
-/

open Erdos934
open ErdosSwarm.Erdos934

-- `h` unfolded, so the statement below is about FC's definition.
example (t d : ℕ) : h t d = sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t} := rfl

example : 30 ≤ h 2 5 := le_h_two_five

example : 30 ≤ h 2 5 ∧ h 2 5 ≤ 42 := by
  refine ⟨le_h_two_five, ?_⟩
  simpa [Finset.sum_range_succ] using h_le_two_mul_geom_sum 2 5 (by decide)

-- The witness: `29` edges, maximum degree `5`, no two edges at distance `≥ 2`.
example : g25.edgeSet.ncard = 29 := g25_ncard_edgeSet
example (v : Fin 12) : (g25.neighborSet v).ncard ≤ 5 := g25_ncard_neighborSet_le v
example : ¬ HasFarEdges g25 2 := g25_not_hasFarEdges

-- Spot checks of the table against the task's edge list.
example : g25.Adj 0 3 ∧ g25.Adj 10 11 ∧ g25.Adj 6 7 := by decide
example : ¬ g25.Adj 0 1 ∧ ¬ g25.Adj 6 11 := by decide
example : g25.degree 0 = 4 ∧ g25.degree 6 = 4 ∧ g25.degree 1 = 5 := by decide +kernel

/-- info: 'ErdosSwarm.Erdos934.le_h_two_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.le_h_two_five
