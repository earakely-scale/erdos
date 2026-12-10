import ErdosSwarm.Erdos934Kneser

/-!
# Erdős Problem 934: `h₃(3) ≥ 23` from an explicit `22`-edge graph

FC's `Erdos934.h t d` is the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` has two edges at distance at least `t`. FC's `erdos_934.variants.h_three_three`
states `h 3 3 = 23`. This file proves the lower half, `23 ≤ h 3 3`.

* `g33` is a graph on `Fin 15` with the `22` edges of `edges33` (found by a SAT search). Vertex
  `8` has degree `2` and the other fourteen vertices have degree `3` (`g33_ncard_neighborSet_le`,
  `g33_ncard_edgeSet`).
* `g33_not_hasFarEdges`: two of its edges are never at distance `≥ 3`. For any two edges, one of
  the four endpoint pairs is equal, adjacent or has a common neighbour (`near33_edges`,
  `near33_spec`). Both are finite checks done by the kernel.
* `le_h_three_three`: `23 ≤ h 3 3`. The `sInf` is bounded using the accepted
  `hasFarEdges_three` (`h₃(3) ≤ 79`).

The matching upper bound `h 3 3 ≤ 23` is not proved here.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- The `22` edges of `g33`, each listed once with the smaller endpoint first. -/
def edges33 : List (Fin 15 × Fin 15) :=
  [(0, 1), (0, 2), (0, 3), (1, 10), (1, 12), (2, 4), (2, 14), (3, 6), (3, 11), (4, 8), (4, 13),
    (5, 6), (5, 8), (5, 12), (6, 7), (7, 10), (7, 14), (9, 11), (9, 12), (9, 14), (10, 13),
    (11, 13)]

/-- Adjacency in `g33`, as a Boolean. -/
def adj33 (a b : Fin 15) : Bool := edges33.contains (a, b) || edges33.contains (b, a)

theorem adj33_comm (a b : Fin 15) : adj33 a b = adj33 b a := by
  unfold adj33
  rw [Bool.or_comm]

theorem adj33_self : ∀ a, adj33 a a = false := by decide

/-- A graph on `15` vertices with `22` edges and maximum degree `3`. -/
def g33 : SimpleGraph (Fin 15) where
  Adj a b := adj33 a b = true
  symm := ⟨fun a b h => by rwa [adj33_comm]⟩
  loopless := ⟨fun a h => by rw [adj33_self] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel g33.Adj := fun a b => inferInstanceAs (Decidable (adj33 a b = true))

theorem g33_adj (a b : Fin 15) : g33.Adj a b ↔ adj33 a b = true := Iff.rfl

theorem g33_card_filter_le : ∀ v : Fin 15,
    (Finset.univ.filter fun w => adj33 v w = true).card ≤ 3 := by decide

/-- `g33` has maximum degree at most `3`. -/
theorem g33_ncard_neighborSet_le (v : Fin 15) : (g33.neighborSet v).ncard ≤ 3 := by
  refine le_trans (le_of_eq ?_) (g33_card_filter_le v)
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [g33_adj]

theorem g33_sum_card_filter :
    ∑ v : Fin 15, (Finset.univ.filter fun w => adj33 v w = true).card = 44 := by decide

/-- `g33` has `22` edges. -/
theorem g33_ncard_edgeSet : g33.edgeSet.ncard = 22 := by
  have h := g33.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, g33.degree v = (Finset.univ.filter fun w => adj33 v w = true).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [g33_adj]
  simp only [hdeg, g33_sum_card_filter] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- `near33 a b`: `a = b`, `a` and `b` are adjacent, or they have a common neighbour. -/
def near33 (a b : Fin 15) : Bool :=
  a == b || adj33 a b || (List.finRange 15).any fun c => adj33 a c && adj33 c b

/-- Near vertices are at distance at most `2`. -/
theorem near33_spec : ∀ a b : Fin 15, near33 a b = true →
    a = b ∨ g33.Adj a b ∨ ∃ c, g33.Adj a c ∧ g33.Adj c b := by
  decide +kernel

/-- Any two edges have a near pair of endpoints. -/
theorem near33_edges : ∀ u v w x : Fin 15, adj33 u v = true → adj33 w x = true →
    (near33 u w || near33 u x || near33 v w || near33 v x) = true := by
  decide +kernel

theorem not_two_lt_edist_of_near33 {a b : Fin 15} (h : near33 a b = true) :
    ¬ (2 : ℕ∞) < g33.edist a b := by
  rw [SimpleGraph.two_lt_edist_iff]
  rintro ⟨hne, hadj, hcn⟩
  rcases near33_spec a b h with h | h | ⟨c, hac, hcb⟩
  · exact hne h
  · exact hadj h
  · have hc : c ∈ g33.commonNeighbors a b :=
      (g33.mem_commonNeighbors).2 ⟨hac, hcb.symm⟩
    rw [hcn] at hc
    exact hc

/-- Any two edges of `g33` are at distance less than `3`. -/
theorem g33_not_hasFarEdges : ¬ HasFarEdges g33 3 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have key : ∀ a ∈ ({u, v} : Set (Fin 15)), ∀ b ∈ ({w, x} : Set (Fin 15)),
      near33 a b = false := by
    intro a ha b hb
    by_contra hn
    exact not_two_lt_edist_of_near33 (by simpa using hn)
      ((three_le_iff_two_lt _).1 (hfar a ha b hb))
  have h := near33_edges u v w x huv hwx
  rw [key u (by simp) w (by simp), key u (by simp) x (by simp), key v (by simp) w (by simp),
    key v (by simp) x (by simp)] at h
  exact Bool.false_ne_true h

/-- **The lower half of `h₃(3) = 23`.** A graph with maximum degree `3` and `22` edges can have
every two edges at distance less than `3`, so `23 ≤ h 3 3`. -/
theorem le_h_three_three : 23 ≤ h 3 3 := by
  have hmem : 79 ∈ {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ 3) → m ≤ G.edgeSet.ncard → HasFarEdges G 3} :=
    fun n G hdeg hE => hasFarEdges_three G hdeg (by omega)
  unfold h
  refine le_csInf ⟨_, hmem⟩ fun m hm => ?_
  by_contra! hlt
  exact g33_not_hasFarEdges (hm 15 g33 g33_ncard_neighborSet_le
    (by rw [g33_ncard_edgeSet]; omega))

end ErdosSwarm.Erdos934
