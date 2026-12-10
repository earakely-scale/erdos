import ErdosSwarm.Erdos934EdgeGrowth
import ErdosSwarm.Erdos934HOne

/-!
# Erdős Problem 934 at maximum degree zero or one

A graph of maximum degree zero has no edges. At maximum degree one, the edge-growth
bound gives at most one edge whenever the graph has no two edges at distance at least
`t`. For every positive `t`, the lower bound already holds at distance one.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- At maximum degree zero the edge threshold is one for every distance. -/
theorem h_degree_zero (t : ℕ) : h t 0 = 1 := by
  have hmem (n : ℕ) (G : SimpleGraph (Fin n)) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 0)
      (hedge : 1 ≤ G.edgeSet.ncard) : HasFarEdges G t := by
    have hbot : G = ⊥ := SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun u v huv =>
      ((Set.ncard_pos (Set.toFinite (G.neighborSet u))).2 ⟨v, huv⟩).not_ge (hdeg u)
    simp [hbot] at hedge
  refine le_antisymm (h_le hmem) ?_
  unfold h
  refine le_csInf ⟨1, hmem⟩ fun m hm => ?_
  by_contra! hlt
  obtain ⟨u, _⟩ := hm 0 ⊥ (fun v => Fin.elim0 v) (by omega)
  exact Fin.elim0 u

/-- At maximum degree one the edge threshold is two for every positive distance. -/
theorem h_degree_one (t : ℕ) (ht : 1 ≤ t) : h t 1 = 2 := by
  have hmem (n : ℕ) (G : SimpleGraph (Fin n)) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 1)
      (hedge : 2 ≤ G.edgeSet.ncard) : HasFarEdges G t := by
    by_contra hfar
    have hlt : G.edgeSet.ncard < 2 := by
      simpa [geom_sum_succ] using ncard_edgeSet_lt_two_mul_geom_sum G hdeg hfar
    exact hlt.not_ge hedge
  refine le_antisymm (h_le hmem) ?_
  unfold h
  refine le_csInf ⟨2, hmem⟩ fun m hm => ?_
  calc
    2 = h 1 1 := (h_one (d := 1) (by decide)).symm
    _ ≤ m := by
      apply h_le
      intro n G hdeg hedge
      obtain ⟨u, v, w, x, huv, hwx, hfar⟩ := hm n G hdeg hedge
      have ht' : (1 : ℕ∞) ≤ (t : ℕ∞) := by exact_mod_cast ht
      exact ⟨u, v, w, x, huv, hwx, fun a ha b hb => ht'.trans (hfar a ha b hb)⟩

end ErdosSwarm.Erdos934
