import ErdosSwarm.Erdos934Monotone

/-!
# The generalized Petersen graph `GP(61,11)` gives `184 ≤ h 7 3`

The 61 outer vertices form a cycle. Each outer vertex has a spoke to the inner vertex
with the same index, and each inner edge advances 11 indices modulo 61. This cubic graph
has 183 edges. Rotating both edges puts the first vertex at index zero on one of the two
layers. For these representatives, the kernel checks that some two endpoints are joined by
a walk of length at most six. The inverse rotation carries this walk back to the given edges.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

private def index73 (v : Fin 122) : Fin 61 :=
  ⟨v.val % 61, Nat.mod_lt _ (by decide)⟩

/-- The three neighbours in each row of the adjacency table of `GP(61,11)`. -/
private def neighbors73 (v : Fin 122) : List (Fin 122) :=
  let i := index73 v
  let outer (j : Fin 61) : Fin 122 := j.castLE (by decide)
  let inner (j : Fin 61) : Fin 122 := Fin.natAdd 61 j
  if v.val < 61 then [outer (i - 1), outer (i + 1), inner i]
  else [outer i, inner (i - 11), inner (i + 11)]

/-- The generalized Petersen graph `GP(61,11)`, with the outer vertices numbered first. -/
def g73 : SimpleGraph (Fin 122) where
  Adj a b := b ∈ neighbors73 a
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel g73.Adj := fun a b => inferInstanceAs (Decidable (b ∈ neighbors73 a))

/-- The outer edge, spoke and inner edge at each index of `GP(61,11)`. -/
theorem g73_adj_gp (i : Fin 61) :
    g73.Adj (Fin.castLE (by decide) i) (Fin.castLE (by decide) (i + 1)) ∧
      g73.Adj (Fin.castLE (by decide) i) (Fin.natAdd 61 i) ∧
      g73.Adj (Fin.natAdd 61 i) (Fin.natAdd 61 (i + 11)) := by
  revert i
  decide +kernel

/-- Each vertex has degree three. -/
theorem g73_degree : ∀ v : Fin 122, g73.degree v = 3 := by decide +kernel

theorem g73_ncard_neighborSet (v : Fin 122) : (g73.neighborSet v).ncard = 3 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    g73_degree]

/-- Summing the degrees on the two layers gives 183 edges. -/
theorem g73_ncard_edgeSet : g73.edgeSet.ncard = 183 := by
  have h := g73.sum_degrees_eq_twice_card_edges
  simp only [g73_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Search up to the given depth, skipping the edge back to the previous vertex.
For the first step the previous vertex is the starting vertex itself. -/
private def withinSteps73 : ℕ → Fin 122 → Fin 122 → Fin 122 → Bool
  | 0, _, a, b => a == b
  | n + 1, prev, a, b =>
    (a == b) || (neighbors73 a).any (fun c => c != prev && withinSteps73 n a c b)

private theorem walk_of_withinSteps73 {n : ℕ} {prev a b : Fin 122}
    (h : withinSteps73 n prev a b = true) : ∃ p : g73.Walk a b, p.length ≤ n := by
  induction n generalizing prev a with
  | zero =>
    have hab : a = b := by simpa [withinSteps73] using h
    subst b
    exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    simp only [withinSteps73, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with rfl | ⟨c, hac, _, hcb⟩
    · exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨p, hp⟩ := ih hcb
      exact ⟨.cons hac p, Nat.succ_le_succ hp⟩

/-- Add the same residue to the indices on both layers. -/
private def shift73 (r : Fin 61) (v : Fin 122) : Fin 122 :=
  let j := index73 v + r
  if v.val < 61 then j.castLE (by decide) else Fin.natAdd 61 j

private theorem shift_neighbors73 : ∀ (r : Fin 61) (u : Fin 122),
    (neighbors73 u).all (fun v => decide (g73.Adj (shift73 r u) (shift73 r v))) = true := by
  decide +kernel

private def rotate73 (r : Fin 61) : g73 →g g73 where
  toFun := shift73 r
  map_rel' {u v} huv := of_decide_eq_true (List.all_eq_true.mp (shift_neighbors73 r u) v huv)

private theorem rotate_back73 : ∀ (r : Fin 61) (v : Fin 122),
    rotate73 r (rotate73 (-r) v) = v := by decide +kernel

private theorem rotate_to_zero73 : ∀ u : Fin 122,
    rotate73 (-(index73 u)) u ∈ ([0, 61] : List (Fin 122)) := by decide +kernel

/-- By rotation the first edge can start at index zero on either layer. -/
private theorem check_edge_pairs73 : ∀ w : Fin 122,
    ([0, 61] : List (Fin 122)).all (fun u => (neighbors73 u).all (fun v =>
      (neighbors73 w).all (fun x =>
        [u, v].any (fun a => [w, x].any (fun b => withinSteps73 6 a a b))))) = true := by
  decide +kernel

private theorem rotate_mem_pair73 {r : Fin 61} {a u v : Fin 122}
    (ha : a ∈ [rotate73 (-r) u, rotate73 (-r) v]) :
    rotate73 r a ∈ ({u, v} : Set _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [rotate_back73]

/-- Any two edges of `g73` have endpoints joined by a walk of length at most six. -/
theorem g73_not_hasFarEdges : ¬ HasFarEdges g73 7 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  let r := index73 u
  let f := rotate73 (-r)
  have hcheck := check_edge_pairs73 (f w)
  simp only [List.all_eq_true, List.any_eq_true] at hcheck
  obtain ⟨a, ha, b, hb, hab⟩ := hcheck (f u) (rotate_to_zero73 u) (f v) (f.map_adj huv)
    (f x) (f.map_adj hwx)
  obtain ⟨p, hp⟩ := walk_of_withinSteps73 hab
  have hdist := hfar _ (rotate_mem_pair73 ha) _ (rotate_mem_pair73 hb)
  have hp' : (p.map (rotate73 r)).length ≤ 6 := by simpa using hp
  have : (7 : ℕ∞) ≤ 6 := hdist.trans ((p.map (rotate73 r)).edist_le.trans (by exact_mod_cast hp'))
  norm_num at this

/-- The 183-edge cubic graph `GP(61,11)` witnesses this lower bound for Erdős Problem 934. -/
theorem le_h_seven_three : 184 ≤ h 7 3 := by
  by_contra! hlt
  apply g73_not_hasFarEdges
  exact hasFarEdges_of_h_le_ncard g73 (fun v => (g73_ncard_neighborSet v).le)
    (by rw [g73_ncard_edgeSet]; omega)

end ErdosSwarm.Erdos934
