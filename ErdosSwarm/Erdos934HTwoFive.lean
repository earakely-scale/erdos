import ErdosSwarm.Erdos934Monotone

/-!
# Erdős Problem 934: `30 ≤ h 2 5` from an explicit `29`-edge graph

FC's `Erdos934.h t d` is the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` has two edges at distance at least `t`. For `t = 2` two edges are far exactly
when they form an induced `2K₂`. This file proves `30 ≤ h 2 5`.

* `g25` is a graph on `Fin 12` with `29` edges, given by the neighbour table `neighbors25`
  (found by a random search). Vertices `0` and `6` have degree `4`, the other ten have degree `5`
  (`g25_ncard_neighborSet_le`, `g25_ncard_edgeSet`).
* `g25_not_hasFarEdges`: for any two edges, some endpoint of one is equal or adjacent to some
  endpoint of the other, so they are at distance at most `1`. The check over all pairs of
  directed edges is one kernel `decide`.
* `le_h_two_five`: `30 ≤ h 2 5`, via `hasFarEdges_of_h_le_ncard`.

`29 = (5d² − 2d + 1)/4` for `d = 5`, the odd-`d` value of Chung, Gyárfás, Tuza and Trotter, but
the matching upper bound `h 2 5 ≤ 30` is not proved here.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- The neighbour lists of `g25`. -/
def neighbors25 : Fin 12 → List (Fin 12) :=
  ![[3, 5, 7, 10], [2, 4, 5, 7, 11], [1, 3, 8, 9, 10], [0, 2, 4, 6, 11], [1, 3, 8, 9, 10],
    [0, 1, 6, 8, 9], [3, 5, 7, 10], [0, 1, 6, 8, 9], [2, 4, 5, 7, 11], [2, 4, 5, 7, 11],
    [0, 2, 4, 6, 11], [1, 3, 8, 9, 10]]

/-- A graph on `12` vertices with `29` edges and maximum degree `5`. -/
def g25 : SimpleGraph (Fin 12) where
  Adj a b := b ∈ neighbors25 a
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel g25.Adj := fun a b => inferInstanceAs (Decidable (b ∈ neighbors25 a))

theorem g25_adj (a b : Fin 12) : g25.Adj a b ↔ b ∈ neighbors25 a := Iff.rfl

/-- Each vertex has degree at most five. -/
theorem g25_degree_le : ∀ v : Fin 12, g25.degree v ≤ 5 := by decide +kernel

/-- `g25` has maximum degree at most `5`. -/
theorem g25_ncard_neighborSet_le (v : Fin 12) : (g25.neighborSet v).ncard ≤ 5 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  exact g25_degree_le v

theorem g25_sum_degrees : ∑ v : Fin 12, g25.degree v = 58 := by decide +kernel

/-- The degree-sum formula gives `29` edges. -/
theorem g25_ncard_edgeSet : g25.edgeSet.ncard = 29 := by
  have h := g25.sum_degrees_eq_twice_card_edges
  rw [g25_sum_degrees] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- For every two directed edges `uv` and `wx`, some endpoint of `uv` is equal or adjacent to
some endpoint of `wx`. -/
private theorem near25_edge_pairs : ∀ u w : Fin 12,
    (neighbors25 u).all (fun v => (neighbors25 w).all (fun x =>
      [u, v].any (fun a => [w, x].any (fun b => a == b || b ∈ neighbors25 a)))) = true := by
  decide +kernel

/-- Equal or adjacent vertices are at distance less than `2`. -/
private theorem edist_lt_two_of_near {a b : Fin 12} (h : (a == b || b ∈ neighbors25 a) = true) :
    g25.edist a b < 2 := by
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | hab
  · rw [SimpleGraph.edist_self]
    norm_num
  · rw [SimpleGraph.edist_eq_one_iff_adj.2 hab]
    norm_num

/-- No two edges of `g25` form an induced `2K₂`. -/
theorem g25_not_hasFarEdges : ¬ HasFarEdges g25 2 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have hcheck := near25_edge_pairs u w
  simp only [List.all_eq_true, List.any_eq_true] at hcheck
  obtain ⟨a, ha, b, hb, hab⟩ := hcheck v huv x hwx
  have hdist := hfar a (by simpa using ha) b (by simpa using hb)
  exact absurd hdist (not_le.2 (by exact_mod_cast edist_lt_two_of_near hab))

/-- **`30 ≤ h 2 5`.** A graph with maximum degree `5` and `29` edges can have no induced `2K₂`. -/
theorem le_h_two_five : 30 ≤ h 2 5 := by
  by_contra! hlt
  exact g25_not_hasFarEdges (hasFarEdges_of_h_le_ncard g25 g25_ncard_neighborSet_le
    (by rw [g25_ncard_edgeSet]; omega))

end ErdosSwarm.Erdos934
