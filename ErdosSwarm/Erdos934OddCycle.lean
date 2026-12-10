import ErdosSwarm.Erdos934Monotone
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The degree-two threshold in Erdős Problem 934

The cycle on `2 * t + 1` vertices witnesses the lower bound. Orient two
distinct edges clockwise. The two arcs between them have a total of
`2 * t - 1` edges, so one joins their endpoints in fewer than `t` steps.
The edge-growth bound at degree two supplies the matching upper bound.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934 SimpleGraph Fin.NatCast

private theorem edist_clockwise_le {n : ℕ} (a : Fin (n + 2)) (k : ℕ) :
    (cycleGraph (n + 2)).edist a (a + (k : Fin (n + 2))) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep (b : Fin (n + 2)) : (cycleGraph (n + 2)).edist b (b + 1) = 1 :=
      edist_eq_one_iff_adj.mpr (cycleGraph_adj.mpr (Or.inr (by simp)))
    simpa only [Nat.cast_succ, ← add_assoc] using
      (SimpleGraph.edist_triangle.trans (add_le_add ih (hstep _).le))

/-- Starting from the head of one edge saves one step on the clockwise arc. -/
private theorem edist_from_successor_le {n : ℕ} {a b : Fin (n + 2)} (hab : a ≠ b) :
    (cycleGraph (n + 2)).edist (a + 1) b ≤ ((b - a).val - 1 : ℕ) := by
  have h := edist_clockwise_le (a + 1) (b - (a + 1)).val
  rw [Fin.cast_val_eq_self, add_sub_cancel, sub_add_eq_sub_sub,
    Fin.val_sub_one_of_ne_zero (sub_ne_zero.mpr hab.symm)] at h
  exact h

private theorem cycle_edge_endpoints {n : ℕ} {u v : Fin (n + 2)}
    (huv : (cycleGraph (n + 2)).Adj u v) :
    ∃ a : Fin (n + 2), ({u, v} : Set _) = {a, a + 1} := by
  rcases cycleGraph_adj.mp huv with h | h
  · exact ⟨v, by rw [sub_eq_iff_eq_add'.mp h, Set.pair_comm]⟩
  · exact ⟨u, by rw [sub_eq_iff_eq_add'.mp h]⟩

private theorem odd_cycle_no_far_edges (r : ℕ) :
    ¬ HasFarEdges (cycleGraph (2 * r + 3)) (r + 1) := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  obtain ⟨a, ha⟩ := cycle_edge_endpoints huv
  obtain ⟨b, hb⟩ := cycle_edge_endpoints hwx
  rw [ha, hb] at hfar
  have hab : a ≠ b := by
    rintro rfl
    have h := hfar a (by simp) a (by simp)
    simp at h
  have hforward : r + 1 ≤ (b - a).val - 1 := by
    exact_mod_cast (hfar (a + 1) (by simp) b (by simp)).trans (edist_from_successor_le hab)
  have hback : r + 1 ≤ (a - b).val - 1 := by
    have h := hfar a (by simp) (b + 1) (by simp)
    rw [SimpleGraph.edist_comm] at h
    exact_mod_cast h.trans (edist_from_successor_le hab.symm)
  rw [← neg_sub b a, Fin.val_neg, if_neg (sub_ne_zero.mpr hab.symm)] at hback
  omega

/-- For positive `t`, the least edge count forcing two edges at distance at least
`t` in a graph of maximum degree at most two is `2 * t + 2`. -/
theorem h_degree_two (t : ℕ) (ht : 1 ≤ t) : h t 2 = 2 * t + 2 := by
  refine le_antisymm (by simpa [Nat.mul_add] using h_le_two_mul_geom_sum t 2 ht) ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let G := cycleGraph (2 * r + 3)
  have hdeg (v : Fin (2 * r + 3)) : G.degree v = 2 := cycleGraph_degree_three_le
  have hcard : G.edgeSet.ncard = 2 * r + 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  by_contra! hlt
  apply odd_cycle_no_far_edges r
  apply hasFarEdges_of_h_le_ncard (t := r.succ) (d := 2) G _ (by omega)
  intro v
  rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree, hdeg]

end ErdosSwarm.Erdos934
