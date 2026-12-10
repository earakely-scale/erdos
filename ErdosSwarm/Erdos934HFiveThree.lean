import ErdosSwarm.Erdos934Monotone

/-!
# The generalized Petersen graph `GP(25,7)` gives `76 ≤ h 5 3` in Erdős Problem 934

`GP(25,7)` has outer vertices `i < 25`, inner vertices `25 + i`, outer edges
`i – (i + 1 mod 25)`, spokes `i – 25 + i` and inner edges `25 + i – 25 + (i + 7 mod 25)`.
It is cubic with 75 edges. For each pair of edges a finite search finds two endpoints
joined by a walk of length at most four, so no two edges are at distance five or more.
The graph therefore witnesses `76 ≤ h 5 3`. The bound is not claimed to be sharp.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- Neighbour lists of `GP(25,7)` on `Fin 50`. -/
private def neighbors53 : Fin 50 → List (Fin 50) :=
  ![[1, 24, 25], [0, 2, 26], [1, 3, 27], [2, 4, 28], [3, 5, 29],
    [4, 6, 30], [5, 7, 31], [6, 8, 32], [7, 9, 33], [8, 10, 34],
    [9, 11, 35], [10, 12, 36], [11, 13, 37], [12, 14, 38], [13, 15, 39],
    [14, 16, 40], [15, 17, 41], [16, 18, 42], [17, 19, 43], [18, 20, 44],
    [19, 21, 45], [20, 22, 46], [21, 23, 47], [22, 24, 48], [0, 23, 49],
    [0, 32, 43], [1, 33, 44], [2, 34, 45], [3, 35, 46], [4, 36, 47],
    [5, 37, 48], [6, 38, 49], [7, 25, 39], [8, 26, 40], [9, 27, 41],
    [10, 28, 42], [11, 29, 43], [12, 30, 44], [13, 31, 45], [14, 32, 46],
    [15, 33, 47], [16, 34, 48], [17, 35, 49], [18, 25, 36], [19, 26, 37],
    [20, 27, 38], [21, 28, 39], [22, 29, 40], [23, 30, 41], [24, 31, 42]]

/-- The generalized Petersen graph `GP(25,7)`, the witness for `76 ≤ h 5 3`. -/
def g53 : SimpleGraph (Fin 50) where
  Adj a b := b ∈ neighbors53 a
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel g53.Adj := fun a b => inferInstanceAs (Decidable (b ∈ neighbors53 a))

/-- `g53` has the outer edges, spokes and inner edges of `GP(25,7)`. -/
theorem g53_adj_gp (i : Fin 25) :
    g53.Adj (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 1)) ∧
      g53.Adj (Fin.castLE (by norm_num) i) (Fin.natAdd 25 i) ∧
      g53.Adj (Fin.natAdd 25 i) (Fin.natAdd 25 (i + 7)) := by
  revert i
  decide +kernel

/-- Each vertex has degree three. -/
theorem g53_degree : ∀ v : Fin 50, g53.degree v = 3 := by decide +kernel

theorem g53_ncard_neighborSet (v : Fin 50) : (g53.neighborSet v).ncard = 3 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    g53_degree]

/-- The degree-sum formula gives 75 edges. -/
theorem g53_ncard_edgeSet : g53.edgeSet.ncard = 75 := by
  have h := g53.sum_degrees_eq_twice_card_edges
  simp only [g53_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Search walks from `a` to `b` in `g53` with at most the given number of steps. -/
private def withinSteps53 : ℕ → Fin 50 → Fin 50 → Bool
  | 0, a, b => a == b
  | n + 1, a, b => (a == b) || (neighbors53 a).any (fun c => withinSteps53 n c b)

private theorem walk_of_withinSteps53 {n : ℕ} {a b : Fin 50} (h : withinSteps53 n a b = true) :
    ∃ p : g53.Walk a b, p.length ≤ n := by
  induction n generalizing a with
  | zero =>
    have hab : a = b := by simpa [withinSteps53] using h
    subst b
    exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    simp only [withinSteps53, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨c, hac, hcb⟩
    · exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨p, hp⟩ := ih hcb
      exact ⟨.cons hac p, Nat.succ_le_succ hp⟩

/-- For each pair of directed edges, the search succeeds for one pair of endpoints. -/
private theorem check_edge_pairs53 : ∀ u w : Fin 50,
    (neighbors53 u).all (fun v => (neighbors53 w).all (fun x =>
      [u, v].any (fun a => [w, x].any (fun b => withinSteps53 4 a b)))) = true := by
  decide +kernel

/-- Every two edges of `g53` have endpoints at distance at most four. -/
theorem g53_not_hasFarEdges : ¬ HasFarEdges g53 5 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have hcheck := check_edge_pairs53 u w
  simp only [List.all_eq_true, List.any_eq_true] at hcheck
  obtain ⟨a, ha, b, hb, hab⟩ := hcheck v huv x hwx
  obtain ⟨p, hp⟩ := walk_of_withinSteps53 hab
  have hdist := hfar a (by simpa using ha) b (by simpa using hb)
  have : (5 : ℕ∞) ≤ 4 := hdist.trans (p.edist_le.trans (by exact_mod_cast hp))
  norm_num at this

/-- The 75-edge cubic graph `GP(25,7)` gives the lower bound `76 ≤ h 5 3`. -/
theorem le_h_five_three : 76 ≤ h 5 3 := by
  by_contra! hlt
  apply g53_not_hasFarEdges
  exact hasFarEdges_of_h_le_ncard g53 (fun v => (g53_ncard_neighborSet v).le)
    (by rw [g53_ncard_edgeSet]; omega)

end ErdosSwarm.Erdos934
