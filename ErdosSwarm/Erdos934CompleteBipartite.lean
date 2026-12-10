import ErdosSwarm.Erdos934Monotone
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# A complete bipartite lower bound for Erdős Problem 934

The two parts of the Turán graph on `2 * d` vertices have size `d`, so every vertex has degree
`d` and the graph has `d ^ 2` edges. Each vertex is adjacent to an endpoint of every edge.
Thus this graph witnesses `d ^ 2 + 1 ≤ h 2 d`, and monotonicity extends the bound to `t ≥ 2`.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934 SimpleGraph

private theorem turanGraph_not_hasFarEdges_two (n r : ℕ) : ¬ HasFarEdges (turanGraph n r) 2 := by
  rintro ⟨u, v, w, x, _, hwx, hfar⟩
  have same_part (y : Fin n) (hy : y ∈ ({w, x} : Set (Fin n))) : u.val % r = y.val % r := by
    by_contra hne
    have hdist := hfar u (by simp) y hy
    rw [edist_eq_one_iff_adj.mpr (turanGraph_adj.mpr hne)] at hdist
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hdist
  exact (turanGraph_adj.mp hwx) ((same_part w (by simp)).symm.trans (same_part x (by simp)))

/-- The complete bipartite graph `K_{d,d}` gives a lower bound for every distance at least two. -/
theorem sq_add_one_le_h_of_two_le (t d : ℕ) (ht : 2 ≤ t) : d ^ 2 + 1 ≤ h t d := by
  refine le_trans ?_ (h_monotone_dist d ht)
  let G := turanGraph (2 * d) 2
  let e : G ≃g completeEquipartiteGraph 2 d := completeEquipartiteGraph.turanGraph.symm
  have hdeg (v : Fin (2 * d)) : (G.neighborSet v).ncard ≤ d := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree,
      ← e.degree_eq v, degree_completeEquipartiteGraph]
    simp
  have hcard : G.edgeSet.ncard = d ^ 2 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, e.card_edgeFinset_eq,
      card_edgeFinset_completeEquipartiteGraph, Nat.choose_self, one_mul]
  by_contra! hlt
  exact turanGraph_not_hasFarEdges_two (2 * d) 2
    (hasFarEdges_of_h_le_ncard G hdeg (by omega))

end ErdosSwarm.Erdos934
