import ErdosSwarm.Erdos934Monotone

/-!
# A cubic graph giving `40 ≤ h 4 3` in Erdős Problem 934

The table below gives a cubic graph on 26 vertices, hence with 39 edges. For each pair
of edges a finite search finds two endpoints joined by a walk of length at most three.
This graph therefore witnesses the lower bound on the far-edge threshold.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

private def neighbors43 : Fin 26 → List (Fin 26) :=
  ![[5, 17, 22], [9, 14, 24], [4, 11, 13], [5, 10, 24], [2, 12, 23],
    [0, 3, 6], [5, 8, 21], [8, 12, 17], [6, 7, 25], [1, 23, 25],
    [3, 18, 23], [2, 15, 22], [4, 7, 16], [2, 18, 21], [1, 20, 21],
    [11, 16, 20], [12, 15, 24], [0, 7, 19], [10, 13, 19], [17, 18, 20],
    [14, 15, 19], [6, 13, 14], [0, 11, 25], [4, 9, 10], [1, 3, 16], [8, 9, 22]]

/-- The 26-vertex witness for the distance-four, degree-three threshold. -/
def g43 : SimpleGraph (Fin 26) where
  Adj a b := b ∈ neighbors43 a
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel g43.Adj := fun a b => inferInstanceAs (Decidable (b ∈ neighbors43 a))

/-- Each vertex has degree three. -/
theorem g43_degree : ∀ v : Fin 26, g43.degree v = 3 := by decide +kernel

theorem g43_ncard_neighborSet (v : Fin 26) : (g43.neighborSet v).ncard = 3 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    g43_degree]

/-- The degree-sum formula gives 39 edges. -/
theorem g43_ncard_edgeSet : g43.edgeSet.ncard = 39 := by
  have h := g43.sum_degrees_eq_twice_card_edges
  simp only [g43_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Search walks from `a` to `b` with at most the given number of steps. -/
private def withinSteps : ℕ → Fin 26 → Fin 26 → Bool
  | 0, a, b => a == b
  | n + 1, a, b => (a == b) || (neighbors43 a).any (fun c => withinSteps n c b)

private theorem walk_of_withinSteps {n : ℕ} {a b : Fin 26} (h : withinSteps n a b = true) :
    ∃ p : g43.Walk a b, p.length ≤ n := by
  induction n generalizing a with
  | zero =>
    have hab : a = b := by simpa [withinSteps] using h
    subst b
    exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    simp only [withinSteps, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨c, hac, hcb⟩
    · exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨p, hp⟩ := ih hcb
      exact ⟨.cons hac p, Nat.succ_le_succ hp⟩

/-- For each pair of directed edges, the search succeeds for one pair of endpoints. -/
private theorem check_edge_pairs : ∀ u w : Fin 26,
    (neighbors43 u).all (fun v => (neighbors43 w).all (fun x =>
      [u, v].any (fun a => [w, x].any (fun b => withinSteps 3 a b)))) = true := by
  decide +kernel

/-- Every two edges of `g43` have endpoints at distance at most three. -/
theorem g43_not_hasFarEdges : ¬ HasFarEdges g43 4 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have hcheck := check_edge_pairs u w
  simp only [List.all_eq_true, List.any_eq_true] at hcheck
  obtain ⟨a, ha, b, hb, hab⟩ := hcheck v huv x hwx
  obtain ⟨p, hp⟩ := walk_of_withinSteps hab
  have hdist := hfar a (by simpa using ha) b (by simpa using hb)
  have : (4 : ℕ∞) ≤ 3 := hdist.trans (p.edist_le.trans (by exact_mod_cast hp))
  norm_num at this

/-- The 39-edge cubic graph `g43` gives the lower bound `40 ≤ h 4 3`. -/
theorem le_h_four_three : 40 ≤ h 4 3 := by
  by_contra! hlt
  apply g43_not_hasFarEdges
  exact hasFarEdges_of_h_le_ncard g43 (fun v => (g43_ncard_neighborSet v).le)
    (by rw [g43_ncard_edgeSet]; omega)

end ErdosSwarm.Erdos934
