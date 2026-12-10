import ErdosSwarm.Erdos934EdgeGrowth

/-!
# Erdős Problem 934: `5 d² + 4 ≤ 4 h₂(d)` for even `d`, from the blown-up 5-cycle

FC's `Erdos934.h t d` is the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` has two edges at distance at least `t`. FC's `erdos_934.variants.h_two`
(Chung–Gyárfás–Tuza–Trotter) states `4 h₂(d) ≤ 5 d² + 4` for all `d`, with equality for even
`d`. This file proves the lower half of the even case.

* `blowC5 m` is the 5-cycle with each vertex replaced by `m` independent vertices, on
  `Fin (5 * m)`. Vertex `i` lies in class `blowC5Class m i : Fin 5` (through `finProdFinEquiv`),
  and two vertices are adjacent when their classes are adjacent in the 5-cycle (`c5Adj`).
* Every vertex has degree `2 * m` (`blowC5_ncard_neighborSet`), and there are `5 * m ^ 2` edges
  (`blowC5_ncard_edgeSet`, from the handshake lemma).
* `blowC5_not_hasFarEdges`: two edges are never at distance `≥ 2`. If the two edges have
  endpoints in a common class, the other endpoint of one edge is adjacent to that endpoint of the
  other. Otherwise they lie over disjoint edges of the 5-cycle, which the 5-cycle joins by an
  edge. This is the finite check `c5Adj_near` on the classes.
* `h_two_ge : 5 * m ^ 2 + 1 ≤ h 2 (2 * m)` and `four_mul_h_two_ge_of_even`. The `sInf` is bounded
  using the accepted edge-growth bound `ncard_edgeSet_lt_two_mul_geom_sum`.

The upper bound `4 h₂(d) ≤ 5 d² + 4` is not proved here.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- Adjacency in the 5-cycle on `Fin 5`. -/
def c5Adj (a b : Fin 5) : Prop := b = a + 1 ∨ a = b + 1

instance : DecidableRel c5Adj := fun a b => by unfold c5Adj; infer_instance

theorem c5Adj_symm {a b : Fin 5} (h : c5Adj a b) : c5Adj b a := h.symm

theorem c5Adj_irrefl : ∀ a : Fin 5, ¬ c5Adj a a := by decide

/-- Every vertex of the 5-cycle has two neighbours. -/
theorem card_filter_c5Adj : ∀ a : Fin 5, (Finset.univ.filter (c5Adj a)).card = 2 := by decide

/-- Any two edges of the 5-cycle are joined by an edge between an endpoint of each. -/
theorem c5Adj_near : ∀ a b c d : Fin 5, c5Adj a b → c5Adj c d →
    c5Adj a c ∨ c5Adj a d ∨ c5Adj b c ∨ c5Adj b d := by decide

/-- The class in `Fin 5` of a vertex of `Fin (5 * m)`. -/
def blowC5Class (m : ℕ) (i : Fin (5 * m)) : Fin 5 := (finProdFinEquiv.symm i).1

/-- The 5-cycle blown up: each vertex becomes `m` independent vertices. -/
def blowC5 (m : ℕ) : SimpleGraph (Fin (5 * m)) where
  Adj i j := c5Adj (blowC5Class m i) (blowC5Class m j)
  symm := ⟨fun _ _ h => c5Adj_symm h⟩
  loopless := ⟨fun _ h => c5Adj_irrefl _ h⟩

instance (m : ℕ) : DecidableRel (blowC5 m).Adj := fun i j =>
  inferInstanceAs (Decidable (c5Adj (blowC5Class m i) (blowC5Class m j)))

theorem blowC5_adj {m : ℕ} {i j : Fin (5 * m)} :
    (blowC5 m).Adj i j ↔ c5Adj (blowC5Class m i) (blowC5Class m j) := Iff.rfl

theorem blowC5_neighborSet (m : ℕ) (i : Fin (5 * m)) :
    (blowC5 m).neighborSet i =
      finProdFinEquiv ''
        ((↑(Finset.univ.filter (c5Adj (blowC5Class m i))) : Set (Fin 5)) ×ˢ Set.univ) := by
  ext j
  rw [Equiv.image_eq_preimage_symm]
  simp [blowC5_adj, blowC5Class]

/-- Every vertex of `blowC5 m` has degree `2 * m`. -/
theorem blowC5_ncard_neighborSet (m : ℕ) (i : Fin (5 * m)) :
    ((blowC5 m).neighborSet i).ncard = 2 * m := by
  rw [blowC5_neighborSet, Set.ncard_image_of_injective _ finProdFinEquiv.injective,
    Set.ncard_prod, Set.ncard_coe_finset, card_filter_c5Adj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem blowC5_degree (m : ℕ) (i : Fin (5 * m)) : (blowC5 m).degree i = 2 * m := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    blowC5_ncard_neighborSet]

/-- `blowC5 m` has `5 * m ^ 2` edges. -/
theorem blowC5_ncard_edgeSet (m : ℕ) : (blowC5 m).edgeSet.ncard = 5 * m ^ 2 := by
  have hsum := (blowC5 m).sum_degrees_eq_twice_card_edges
  simp only [blowC5_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [Set.ncard_eq_toFinset_card']
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  rw [← SimpleGraph.edgeFinset, ← hsum]
  ring

/-- Any two edges of `blowC5 m` have adjacent endpoints, so they are at distance less than `2`. -/
theorem blowC5_not_hasFarEdges (m : ℕ) : ¬ HasFarEdges (blowC5 m) 2 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have key : ∀ a ∈ ({u, v} : Set (Fin (5 * m))), ∀ b ∈ ({w, x} : Set (Fin (5 * m))),
      ¬ (blowC5 m).Adj a b := by
    intro a ha b hb hab
    have h2 := hfar a ha b hb
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hab] at h2
    exact absurd h2 (by decide)
  rcases c5Adj_near _ _ _ _ huv hwx with h | h | h | h
  · exact key u (by simp) w (by simp) h
  · exact key u (by simp) x (by simp) h
  · exact key v (by simp) w (by simp) h
  · exact key v (by simp) x (by simp) h

/-- **The lower half of `h_two` at `d = 2 m`.** The blown-up 5-cycle has maximum degree `2 m`,
`5 m²` edges, and no two edges at distance `≥ 2`, so `5 m² + 1 ≤ h 2 (2 m)`. -/
theorem h_two_ge (m : ℕ) : 5 * m ^ 2 + 1 ≤ h 2 (2 * m) := by
  have hmem : 2 * ∑ j ∈ Finset.range (2 + 1), (2 * m - 1) ^ j ∈
      {k : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ 2 * m) → k ≤ G.edgeSet.ncard → HasFarEdges G 2} := by
    intro n G hdeg hE
    by_contra hfar
    exact (ncard_edgeSet_lt_two_mul_geom_sum G hdeg hfar).not_ge hE
  unfold h
  refine le_csInf ⟨_, hmem⟩ fun k hk => ?_
  by_contra! hlt
  exact blowC5_not_hasFarEdges m (hk (5 * m) (blowC5 m)
    (fun v => (blowC5_ncard_neighborSet m v).le)
    (by rw [blowC5_ncard_edgeSet]; exact Nat.le_of_lt_succ hlt))

/-- **The lower half of the even case of FC's `erdos_934.variants.h_two`:**
`5 d² + 4 ≤ 4 h₂(d)` for even `d`. -/
theorem four_mul_h_two_ge_of_even {d : ℕ} (hd : Even d) : 5 * d ^ 2 + 4 ≤ 4 * h 2 d := by
  obtain ⟨m, rfl⟩ := hd
  have hm := h_two_ge m
  rw [← two_mul]
  calc 5 * (2 * m) ^ 2 + 4 = 4 * (5 * m ^ 2 + 1) := by ring
    _ ≤ 4 * h 2 (2 * m) := Nat.mul_le_mul_left 4 hm

end ErdosSwarm.Erdos934
