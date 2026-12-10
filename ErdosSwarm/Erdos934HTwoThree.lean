import ErdosSwarm.Erdos934Monotone

/-!
# Erdős Problem 934: `11 ≤ h 2 3` from an explicit `10`-edge graph

FC's `Erdos934.h t d` is the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` has two edges at distance at least `t`. This file proves `11 ≤ h 2 3`.

* `g23` is the graph on `Fin 7` with the `10` edges of `edges23`. Vertex `6` has degree `2` and
  the other six vertices have degree `3` (`g23_ncard_neighborSet_le`, `g23_ncard_edgeSet`).
* `g23_not_hasFarEdges`: two of its edges are never at distance `≥ 2`. For any two edges, some
  endpoint of one is equal or adjacent to some endpoint of the other (`near23_edges`, a finite
  check done by the kernel), and such a pair has `edist ≤ 1`.
* `le_h_two_three`: `11 ≤ h 2 3`, via `hasFarEdges_of_h_le_ncard`.

With `h_le_two_mul_geom_sum 2 3` this gives `11 ≤ h 2 3 ≤ 14`. Whether `11` is sharp is not
checked here.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- The `10` edges of `g23`, each listed once with the smaller endpoint first. -/
def edges23 : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 6), (5, 6)]

/-- Adjacency in `g23`, as a Boolean. -/
def adj23 (a b : Fin 7) : Bool := edges23.contains (a, b) || edges23.contains (b, a)

theorem adj23_comm (a b : Fin 7) : adj23 a b = adj23 b a := by
  unfold adj23
  rw [Bool.or_comm]

theorem adj23_self : ∀ a, adj23 a a = false := by decide

/-- A graph on `7` vertices with `10` edges and maximum degree `3`. -/
def g23 : SimpleGraph (Fin 7) where
  Adj a b := adj23 a b = true
  symm := ⟨fun a b h => by rwa [adj23_comm]⟩
  loopless := ⟨fun a h => by rw [adj23_self] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel g23.Adj := fun a b => inferInstanceAs (Decidable (adj23 a b = true))

theorem g23_adj (a b : Fin 7) : g23.Adj a b ↔ adj23 a b = true := Iff.rfl

theorem g23_card_filter_le : ∀ v : Fin 7,
    (Finset.univ.filter fun w => adj23 v w = true).card ≤ 3 := by decide

/-- `g23` has maximum degree at most `3`. -/
theorem g23_ncard_neighborSet_le (v : Fin 7) : (g23.neighborSet v).ncard ≤ 3 := by
  refine le_trans (le_of_eq ?_) (g23_card_filter_le v)
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [g23_adj]

theorem g23_sum_card_filter :
    ∑ v : Fin 7, (Finset.univ.filter fun w => adj23 v w = true).card = 20 := by decide

/-- `g23` has `10` edges. -/
theorem g23_ncard_edgeSet : g23.edgeSet.ncard = 10 := by
  have h := g23.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, g23.degree v = (Finset.univ.filter fun w => adj23 v w = true).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [g23_adj]
  simp only [hdeg, g23_sum_card_filter] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- `near23 a b`: `a = b` or `a` and `b` are adjacent. -/
def near23 (a b : Fin 7) : Bool := a == b || adj23 a b

/-- Any two edges have a near pair of endpoints. -/
theorem near23_edges : ∀ u v w x : Fin 7, adj23 u v = true → adj23 w x = true →
    (near23 u w || near23 u x || near23 v w || near23 v x) = true := by
  decide +kernel

/-- Near vertices are at distance less than `2`. -/
theorem not_two_le_edist_of_near23 {a b : Fin 7} (h : near23 a b = true) :
    ¬ (2 : ℕ∞) ≤ g23.edist a b := by
  simp only [near23, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hab
  · rw [SimpleGraph.edist_self]
    decide
  · rw [SimpleGraph.edist_eq_one_iff_adj.2 hab]
    decide

/-- Any two edges of `g23` are at distance less than `2`. -/
theorem g23_not_hasFarEdges : ¬ HasFarEdges g23 2 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have key : ∀ a ∈ ({u, v} : Set (Fin 7)), ∀ b ∈ ({w, x} : Set (Fin 7)),
      near23 a b = false := by
    intro a ha b hb
    by_contra hn
    exact not_two_le_edist_of_near23 (by simpa using hn) (hfar a ha b hb)
  have h := near23_edges u v w x huv hwx
  rw [key u (by simp) w (by simp), key u (by simp) x (by simp), key v (by simp) w (by simp),
    key v (by simp) x (by simp)] at h
  exact Bool.false_ne_true h

/-- A graph with maximum degree `3` and `10` edges can have every two edges at distance less
than `2`, so `11 ≤ h 2 3`. -/
theorem le_h_two_three : 11 ≤ h 2 3 := by
  by_contra! hlt
  exact g23_not_hasFarEdges (hasFarEdges_of_h_le_ncard g23 g23_ncard_neighborSet_le
    (by rw [g23_ncard_edgeSet]; omega))

end ErdosSwarm.Erdos934
