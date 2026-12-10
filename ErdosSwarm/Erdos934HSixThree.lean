import ErdosSwarm.Erdos934Monotone

/-!
# The generalized Petersen graph `GP(41,9)` gives `124 ≤ h 6 3` in Erdős Problem 934

`GP(41,9)` has outer vertices `i < 41`, inner vertices `41 + i`, outer edges
`i – (i + 1 mod 41)`, spokes `i – 41 + i` and inner edges `41 + i – 41 + (i + 9 mod 41)`.
It is cubic with 123 edges. For each pair of edges a finite search finds two endpoints
joined by a walk of length at most five, so no two edges are at distance six or more.
The graph therefore witnesses `124 ≤ h 6 3`. The bound is not claimed to be sharp.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- Neighbour lists of `GP(41,9)` on `Fin 82`. -/
private def neighbors63 : Fin 82 → List (Fin 82) :=
  ![[1, 40, 41], [0, 2, 42], [1, 3, 43], [2, 4, 44], [3, 5, 45],
    [4, 6, 46], [5, 7, 47], [6, 8, 48], [7, 9, 49], [8, 10, 50],
    [9, 11, 51], [10, 12, 52], [11, 13, 53], [12, 14, 54], [13, 15, 55],
    [14, 16, 56], [15, 17, 57], [16, 18, 58], [17, 19, 59], [18, 20, 60],
    [19, 21, 61], [20, 22, 62], [21, 23, 63], [22, 24, 64], [23, 25, 65],
    [24, 26, 66], [25, 27, 67], [26, 28, 68], [27, 29, 69], [28, 30, 70],
    [29, 31, 71], [30, 32, 72], [31, 33, 73], [32, 34, 74], [33, 35, 75],
    [34, 36, 76], [35, 37, 77], [36, 38, 78], [37, 39, 79], [38, 40, 80],
    [0, 39, 81], [0, 50, 73], [1, 51, 74], [2, 52, 75], [3, 53, 76],
    [4, 54, 77], [5, 55, 78], [6, 56, 79], [7, 57, 80], [8, 58, 81],
    [9, 41, 59], [10, 42, 60], [11, 43, 61], [12, 44, 62], [13, 45, 63],
    [14, 46, 64], [15, 47, 65], [16, 48, 66], [17, 49, 67], [18, 50, 68],
    [19, 51, 69], [20, 52, 70], [21, 53, 71], [22, 54, 72], [23, 55, 73],
    [24, 56, 74], [25, 57, 75], [26, 58, 76], [27, 59, 77], [28, 60, 78],
    [29, 61, 79], [30, 62, 80], [31, 63, 81], [32, 41, 64], [33, 42, 65],
    [34, 43, 66], [35, 44, 67], [36, 45, 68], [37, 46, 69], [38, 47, 70],
    [39, 48, 71], [40, 49, 72]]

/-- The generalized Petersen graph `GP(41,9)`, the witness for `124 ≤ h 6 3`. -/
def g63 : SimpleGraph (Fin 82) where
  Adj a b := b ∈ neighbors63 a
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel g63.Adj := fun a b => inferInstanceAs (Decidable (b ∈ neighbors63 a))

/-- `g63` has the outer edges, spokes and inner edges of `GP(41,9)`. -/
theorem g63_adj_gp (i : Fin 41) :
    g63.Adj (Fin.castLE (by norm_num) i) (Fin.castLE (by norm_num) (i + 1)) ∧
      g63.Adj (Fin.castLE (by norm_num) i) (Fin.natAdd 41 i) ∧
      g63.Adj (Fin.natAdd 41 i) (Fin.natAdd 41 (i + 9)) := by
  revert i
  decide +kernel

/-- Each vertex has degree three. -/
theorem g63_degree : ∀ v : Fin 82, g63.degree v = 3 := by decide +kernel

theorem g63_ncard_neighborSet (v : Fin 82) : (g63.neighborSet v).ncard = 3 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    g63_degree]

/-- The degree-sum formula gives 123 edges. -/
theorem g63_ncard_edgeSet : g63.edgeSet.ncard = 123 := by
  have h := g63.sum_degrees_eq_twice_card_edges
  simp only [g63_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Search walks from `a` to `b` in `g63` with at most the given number of steps. -/
private def withinSteps63 : ℕ → Fin 82 → Fin 82 → Bool
  | 0, a, b => a == b
  | n + 1, a, b => (a == b) || (neighbors63 a).any (fun c => withinSteps63 n c b)

private theorem walk_of_withinSteps63 {n : ℕ} {a b : Fin 82} (h : withinSteps63 n a b = true) :
    ∃ p : g63.Walk a b, p.length ≤ n := by
  induction n generalizing a with
  | zero =>
    have hab : a = b := by simpa [withinSteps63] using h
    subst b
    exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    simp only [withinSteps63, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨c, hac, hcb⟩
    · exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨p, hp⟩ := ih hcb
      exact ⟨.cons hac p, Nat.succ_le_succ hp⟩

/-- For each pair of directed edges, the search succeeds for one pair of endpoints. -/
private theorem check_edge_pairs63 : ∀ u w : Fin 82,
    (neighbors63 u).all (fun v => (neighbors63 w).all (fun x =>
      [u, v].any (fun a => [w, x].any (fun b => withinSteps63 5 a b)))) = true := by
  decide +kernel

/-- Every two edges of `g63` have endpoints at distance at most five. -/
theorem g63_not_hasFarEdges : ¬ HasFarEdges g63 6 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have hcheck := check_edge_pairs63 u w
  simp only [List.all_eq_true, List.any_eq_true] at hcheck
  obtain ⟨a, ha, b, hb, hab⟩ := hcheck v huv x hwx
  obtain ⟨p, hp⟩ := walk_of_withinSteps63 hab
  have hdist := hfar a (by simpa using ha) b (by simpa using hb)
  have : (6 : ℕ∞) ≤ 5 := hdist.trans (p.edist_le.trans (by exact_mod_cast hp))
  norm_num at this

/-- The 123-edge cubic graph `GP(41,9)` gives the lower bound `124 ≤ h 6 3`. -/
theorem le_h_six_three : 124 ≤ h 6 3 := by
  by_contra! hlt
  apply g63_not_hasFarEdges
  exact hasFarEdges_of_h_le_ncard g63 (fun v => (g63_ncard_neighborSet v).le)
    (by rw [g63_ncard_edgeSet]; omega)

end ErdosSwarm.Erdos934
