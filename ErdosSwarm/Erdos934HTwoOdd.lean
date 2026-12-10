import ErdosSwarm.Erdos934HTwoEven
import ErdosSwarm.Erdos934Monotone

/-!
# An odd-degree lower bound for Erdős Problem 934

Replace the vertices of a five-cycle by independent sets of sizes `k+1, k+1, k, k, k`
in cyclic order, joining consecutive sets by complete bipartite graphs. For any two edges,
an endpoint of one is adjacent to an endpoint of the other. The graph has `5k² + 4k + 1` edges
and maximum degree `2k + 1`, so the threshold `h 2 (2*k+1)` is at least `5k² + 4k + 2`.

The construction gives the lower bound for odd degree in the bounded-degree induced-`2K₂`
problem of Chung, Gyárfás, Tuza and Trotter [CGTT90 in Formal Conjectures, problem 934].
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934 Finset

/-- The first two consecutive classes each receive one extra vertex. -/
def blowC5OddClassSize (k : ℕ) (c : Fin 5) : ℕ := if c.val < 2 then k + 1 else k

/-- The first `blowC5OddClassSize k c` positions in class `c` take part in the blow-up. -/
abbrev blowC5OddKept (k : ℕ) (v : Fin (5 * (k + 1))) : Prop :=
  (finProdFinEquiv.symm v).2.val < blowC5OddClassSize k (blowC5Class (k + 1) v)

/-- The five-cycle with unequal class sizes. The three unused positions are isolated. -/
def blowC5Odd (k : ℕ) : SimpleGraph (Fin (5 * (k + 1))) where
  Adj v w := blowC5OddKept k v ∧ blowC5OddKept k w ∧
    c5Adj (blowC5Class (k + 1) v) (blowC5Class (k + 1) w)
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, c5Adj_symm h.2.2⟩⟩
  loopless := ⟨fun _ h => c5Adj_irrefl _ h.2.2⟩

instance (k : ℕ) : DecidableRel (blowC5Odd k).Adj := fun v w =>
  inferInstanceAs (Decidable (blowC5OddKept k v ∧ blowC5OddKept k w ∧
    c5Adj (blowC5Class (k + 1) v) (blowC5Class (k + 1) w)))

private theorem sum_kept_classes (k : ℕ) (f : Fin 5 → ℕ) :
    (∑ v, if blowC5OddKept k v then f (blowC5Class (k + 1) v) else 0) =
      ∑ c, blowC5OddClassSize k c * f c := by
  rw [← finProdFinEquiv.sum_comp (fun v => if blowC5OddKept k v then
    f (blowC5Class (k + 1) v) else 0), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  have hs : blowC5OddClassSize k c ≤ k + 1 := by
    unfold blowC5OddClassSize
    split <;> omega
  simp [blowC5OddKept, blowC5Class, ← sum_filter, Fin.card_filter_val_lt, min_eq_right hs]

private theorem sum_adj_classes (k : ℕ) (c : Fin 5) :
    (∑ b, blowC5OddClassSize k b * (if c5Adj c b then 1 else 0)) =
      if c = 3 then 2 * k else 2 * k + 1 := by
  fin_cases c <;> simp +decide [Fin.sum_univ_five, blowC5OddClassSize] <;> omega

/-- A kept vertex in class three has degree `2k`. Every other kept vertex has degree `2k+1`. -/
theorem blowC5Odd_degree (k : ℕ) (v : Fin (5 * (k + 1))) :
    (blowC5Odd k).degree v = if blowC5OddKept k v then
      (if blowC5Class (k + 1) v = 3 then 2 * k else 2 * k + 1) else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
  by_cases hv : blowC5OddKept k v
  · simp only [blowC5Odd, hv, true_and, if_true, ite_and]
    exact (sum_kept_classes k (fun b => if c5Adj (blowC5Class (k + 1) v) b then 1 else 0)).trans
      (sum_adj_classes k _)
  · simp only [blowC5Odd, hv, false_and, if_false, sum_const_zero]

/-- Summing the degrees of the five classes gives twice the edge count. -/
theorem blowC5Odd_ncard_edgeSet (k : ℕ) :
    (blowC5Odd k).edgeSet.ncard = 5 * k ^ 2 + 4 * k + 1 := by
  have hsum := (blowC5Odd k).sum_degrees_eq_twice_card_edges
  simp_rw [blowC5Odd_degree] at hsum
  rw [sum_kept_classes k (fun c => if c = 3 then 2 * k else 2 * k + 1),
    Fin.sum_univ_five] at hsum
  simp +decide [blowC5OddClassSize] at hsum
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  nlinarith only [hsum]

/-- Two edges of the blow-up always have adjacent endpoints. -/
theorem blowC5Odd_not_hasFarEdges (k : ℕ) : ¬ HasFarEdges (blowC5Odd k) 2 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have apart (a : Fin (5 * (k + 1))) (ha : a ∈ ({u, v} : Set _))
      (b : Fin (5 * (k + 1))) (hb : b ∈ ({w, x} : Set _)) (hab : (blowC5Odd k).Adj a b) :
      False := by
    have hdist := hfar a ha b hb
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hab] at hdist
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hdist
  rcases c5Adj_near _ _ _ _ huv.2.2 hwx.2.2 with h | h | h | h
  · exact apart u (by simp) w (by simp) ⟨huv.1, hwx.1, h⟩
  · exact apart u (by simp) x (by simp) ⟨huv.1, hwx.2.1, h⟩
  · exact apart v (by simp) w (by simp) ⟨huv.2.1, hwx.1, h⟩
  · exact apart v (by simp) x (by simp) ⟨huv.2.1, hwx.2.1, h⟩

/-- An odd-degree five-cycle blow-up witnesses this lower bound on the far-edge threshold. -/
theorem h_two_ge_odd (k : ℕ) : 5 * k ^ 2 + 4 * k + 2 ≤ h 2 (2 * k + 1) := by
  by_contra! hlt
  apply blowC5Odd_not_hasFarEdges k
  apply hasFarEdges_of_h_le_ncard (d := 2 * k + 1)
  · intro v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree, blowC5Odd_degree]
    split_ifs <;> omega
  · rw [blowC5Odd_ncard_edgeSet]
    omega

/-- The odd-degree bound expressed directly in terms of the maximum degree `d`. -/
theorem four_mul_h_two_ge_of_odd {d : ℕ} (hd : Odd d) :
    5 * d ^ 2 + 5 ≤ 4 * h 2 d + 2 * d := by
  obtain ⟨k, rfl⟩ := hd
  nlinarith only [h_two_ge_odd k]

end ErdosSwarm.Erdos934
