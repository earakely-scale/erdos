import ErdosSwarm.Erdos934HOne
import ErdosSwarm.Erdos934HTwoEven
import ErdosSwarm.Erdos934Monotone

/-!
# Far edges at maximum degree two in Erdős Problem 934

At distance one, the triangle has three edges and every pair of edges meets.
At distance two, the five-cycle supplies the lower bound `h_two_ge 1`.
The edge-growth bound gives the matching upper bounds of four and six.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- Four edges force a vertex-disjoint pair at maximum degree two. -/
theorem h_one_degree_two : h 1 2 = 4 := by
  refine le_antisymm (by simpa using h_le_two_mul_geom_sum 1 2 (by decide)) ?_
  by_contra! hlt
  let G : SimpleGraph (Fin 3) := ⊤
  have hdeg (v : Fin 3) : (G.neighborSet v).ncard ≤ 2 := by
    rw [SimpleGraph.neighborSet_top, Set.ncard_compl, Set.ncard_singleton,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : G.edgeSet.ncard = 3 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hnear : ¬ HasFarEdges G 1 := by
    rw [hasFarEdges_one_iff]
    decide
  exact hnear (hasFarEdges_of_h_le_ncard G hdeg (by omega))

/-- Six edges force two edges at distance at least two at maximum degree two. -/
theorem h_two_degree_two : h 2 2 = 6 :=
  le_antisymm (by simpa using h_le_two_mul_geom_sum 2 2 (by decide)) (h_two_ge 1)

end ErdosSwarm.Erdos934
