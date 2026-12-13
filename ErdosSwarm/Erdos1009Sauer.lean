import FormalConjectures.ErdosProblems.«1009»

/-!
# Erdős Problem 1009: Sauer's example

We prove `Erdos1009.erdos_1009.variants.sauer`: for `n = 2r + 4` there is a graph on `n`
vertices with `⌊n²/4⌋ + 2n - 6` edges in which every family of triangles that pairwise share at
most one vertex has at most `2n - 7` members.

The graph `sauer r` on `Fin (2r + 4)` is the complete tripartite graph `K_{4,r,r}` with a `K₄` on
the part `C = {v < 4}`: two distinct vertices are adjacent unless both lie outside `C` and on the
same side of `r + 4`.

* `card_edgeFinset`: vertices of `C` have degree `2r + 3`, the others `r + 4`, so by the
  handshake lemma there are `r² + 8r + 6` edges.
* `card_le`: outside `C` the graph is bipartite, so every triangle meets `C`. A triangle not
  inside `C` has exactly two ordered pairs `(x, y)` with `x ∈ C`, `y ∉ C`, and two triangles of
  the family share no such pair, so there are at most `4 · 2r / 2 = 4r` of them. Two triangles
  inside the 4-set `C` share two vertices, so at most one triangle of the family lies in `C`.
-/

namespace ErdosSwarm.Erdos1009

open Finset

/-- Sauer's graph: `K_{4,r,r}` plus a `K₄` on `{v < 4}`. -/
def sauer (r : ℕ) : SimpleGraph (Fin (2 * r + 4)) where
  Adj u v := u ≠ v ∧ ¬ (4 ≤ u.val ∧ 4 ≤ v.val ∧ (u.val < r + 4 ↔ v.val < r + 4))
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun ⟨a, b, c⟩ => h2 ⟨b, a, c.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (r : ℕ) : DecidableRel (sauer r).Adj := fun u v => by
  unfold sauer; infer_instance

theorem sauer_adj {r : ℕ} {u v : Fin (2 * r + 4)} :
    (sauer r).Adj u v ↔ u ≠ v ∧ ¬ (4 ≤ u.val ∧ 4 ≤ v.val ∧ (u.val < r + 4 ↔ v.val < r + 4)) :=
  Iff.rfl

/-- Counting a filter of `Fin n` through the values. -/
theorem card_filter_fin {n : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    #(univ.filter (fun u : Fin n => p u.val)) = #((range n).filter p) := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ ⟨a.isLt, ha⟩, fun ⟨h1, h2⟩ => ⟨⟨x, h1⟩, h2, rfl⟩⟩

theorem card_lt_four (r : ℕ) : #(univ.filter (fun u : Fin (2 * r + 4) => u.val < 4)) = 4 := by
  rw [card_filter_fin (· < 4)]
  have : (range (2 * r + 4)).filter (· < 4) = range 4 := by
    ext x; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

theorem card_not_lt_four (r : ℕ) :
    #(univ.filter (fun u : Fin (2 * r + 4) => ¬ u.val < 4)) = 2 * r := by
  rw [card_filter_fin (fun x => ¬ x < 4)]
  have : (range (2 * r + 4)).filter (fun x => ¬ x < 4) = Ico 4 (2 * r + 4) := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem card_side (r : ℕ) (b : Prop) [Decidable b] :
    #(univ.filter (fun u : Fin (2 * r + 4) => 4 ≤ u.val ∧ (u.val < r + 4 ↔ b))) = r := by
  rw [card_filter_fin (fun x => 4 ≤ x ∧ (x < r + 4 ↔ b))]
  by_cases hb : b
  · have : (range (2 * r + 4)).filter (fun x => 4 ≤ x ∧ (x < r + 4 ↔ b)) = Ico 4 (r + 4) := by
      ext x; simp only [mem_filter, mem_range, mem_Ico, hb, iff_true]; omega
    rw [this, Nat.card_Ico]; omega
  · have : (range (2 * r + 4)).filter (fun x => 4 ≤ x ∧ (x < r + 4 ↔ b)) =
        Ico (r + 4) (2 * r + 4) := by
      ext x; simp only [mem_filter, mem_range, mem_Ico, hb, iff_false]; omega
    rw [this, Nat.card_Ico]; omega

theorem degree_sauer (r : ℕ) (v : Fin (2 * r + 4)) :
    (sauer r).degree v = if v.val < 4 then 2 * r + 3 else r + 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  split_ifs with hv
  · have : univ.filter ((sauer r).Adj v) = univ.erase v := by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, sauer_adj]; omega
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  · have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r + 4))))
      (fun u : Fin (2 * r + 4) => 4 ≤ u.val ∧ (u.val < r + 4 ↔ v.val < r + 4))
    rw [card_side, card_univ, Fintype.card_fin] at h
    have : univ.filter ((sauer r).Adj v) =
        univ.filter (fun u : Fin (2 * r + 4) => ¬ (4 ≤ u.val ∧ (u.val < r + 4 ↔ v.val < r + 4))) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, sauer_adj]
      constructor
      · rintro ⟨-, h2⟩ ⟨h3, h4⟩; exact h2 ⟨by omega, h3, h4.symm⟩
      · intro h1
        refine ⟨fun h => h1 ⟨by subst h; omega, by subst h; exact Iff.rfl⟩, fun ⟨_, h3, h4⟩ => ?_⟩
        exact h1 ⟨h3, h4.symm⟩
    rw [this]; omega

theorem card_edgeFinset (r : ℕ) : #(sauer r).edgeFinset = r ^ 2 + 8 * r + 6 := by
  have h := (sauer r).sum_degrees_eq_twice_card_edges
  simp only [degree_sauer] at h
  rw [Fin.sum_univ_eq_sum_range (fun x => if x < 4 then 2 * r + 3 else r + 4), sum_ite,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  have h1 : (range (2 * r + 4)).filter (· < 4) = range 4 := by
    ext x; simp only [mem_filter, mem_range]; omega
  have h2 : (range (2 * r + 4)).filter (fun x => ¬ x < 4) = Ico 4 (2 * r + 4) := by
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [h1, h2, card_range, Nat.card_Ico] at h
  have : (2 * r + 4 - 4) * (r + 4) = 2 * (r ^ 2 + 4 * r) := by
    rw [show 2 * r + 4 - 4 = 2 * r by omega]; ring
  rw [this] at h
  omega

/-- Edge count in the form of FC's statement. -/
theorem edgeSet_ncard (r : ℕ) :
    (sauer r).edgeSet.ncard = (2 * r + 4) ^ 2 / 4 + 2 * (2 * r + 4) - 6 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset]
  have : (2 * r + 4) ^ 2 / 4 = r ^ 2 + 4 * r + 4 := by
    rw [show (2 * r + 4) ^ 2 = 4 * (r ^ 2 + 4 * r + 4) by ring]; omega
  rw [this]; omega

/-- A triangle of `sauer r` meets `{v < 4}`. -/
theorem exists_lt_four {r : ℕ} {t : Finset (Fin (2 * r + 4))} (ht : (sauer r).IsNClique 3 t) :
    ∃ x ∈ t, x.val < 4 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  rw [sauer_adj] at hab hac hbc
  by_contra h
  push Not at h
  have ha := h a (by simp); have hb := h b (by simp); have hc := h c (by simp)
  by_cases h1 : a.val < r + 4 <;> by_cases h2 : b.val < r + 4 <;> by_cases h3 : c.val < r + 4 <;>
    simp_all

/-- Two members of the family share at most one vertex, so two distinct members never share
two distinct vertices. -/
theorem eq_of_pair {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    (hP : (T : Set (Finset α)).Pairwise (fun s t => (s ∩ t).card ≤ 1)) {s t : Finset α}
    (hs : s ∈ T) (ht : t ∈ T) {x y : α} (hxy : x ≠ y) (hxs : x ∈ s) (hys : y ∈ s)
    (hxt : x ∈ t) (hyt : y ∈ t) : s = t := by
  by_contra hne
  have h := hP hs ht hne
  have : ({x, y} : Finset α) ⊆ s ∩ t := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [*]
  have := card_le_card this
  rw [card_pair hxy] at this
  omega

/-- Sauer's bound on families of triangles that pairwise share at most one vertex. -/
theorem card_le (r : ℕ) (T : Finset (Finset (Fin (2 * r + 4))))
    (hT : ∀ t ∈ T, (sauer r).IsNClique 3 t)
    (hP : (T : Set (Finset (Fin (2 * r + 4)))).Pairwise (fun s t => (s ∩ t).card ≤ 1)) :
    T.card ≤ 2 * (2 * r + 4) - 7 := by
  set C : Finset (Fin (2 * r + 4)) := univ.filter (fun u => u.val < 4) with hC
  have hsplit := card_filter_add_card_filter_not (s := T) (fun t => t ⊆ C)
  -- at most one triangle inside `C`
  have h0 : #(T.filter (fun t => t ⊆ C)) ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    by_contra hne
    have h1 := hP ha.1 hb.1 hne
    have h2 := card_union_add_card_inter a b
    have h3 : #(a ∪ b) ≤ 4 := (card_le_card (union_subset ha.2 hb.2)).trans (card_lt_four r).le
    rw [(hT a ha.1).card_eq, (hT b hb.1).card_eq] at h2
    omega
  -- the cross pairs of a triangle
  set X : Finset (Fin (2 * r + 4)) → Finset (Fin (2 * r + 4) × Fin (2 * r + 4)) :=
    fun t => t.filter (· ∈ C) ×ˢ t.filter (· ∉ C) with hX
  have hXcard : ∀ t ∈ T.filter (fun t => ¬ t ⊆ C), #(X t) = 2 := by
    intro t ht
    rw [mem_filter] at ht
    have h3 := (hT t ht.1).card_eq
    have hsum := card_filter_add_card_filter_not (s := t) (· ∈ C)
    obtain ⟨x, hxt, hx⟩ := exists_lt_four (hT t ht.1)
    have hk1 : 1 ≤ #(t.filter (· ∈ C)) :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hxt, by simp [hC, hx]⟩⟩
    obtain ⟨y, hyt, hy⟩ := not_subset.1 ht.2
    have hk2 : 1 ≤ #(t.filter (· ∉ C)) := card_pos.2 ⟨y, mem_filter.2 ⟨hyt, hy⟩⟩
    rw [hX, card_product]
    generalize #(t.filter (· ∈ C)) = k at *
    generalize #(t.filter (· ∉ C)) = l at *
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) := by omega
    all_goals rfl
  have hdisj : ((T.filter (fun t => ¬ t ⊆ C) : Finset _) : Set (Finset (Fin (2 * r + 4)))).PairwiseDisjoint X := by
    intro s hs t ht hne
    rw [coe_filter, Set.mem_ofPred_eq] at hs ht
    rw [Function.onFun, disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [hX, mem_product, mem_filter] at h1 h2
    have hxy : x ≠ y := fun h => h1.2.2 (h ▸ h1.1.2)
    exact hne (eq_of_pair hP hs.1 ht.1 hxy h1.1.1 h1.2.1 h2.1.1 h2.2.1)
  have hsub : (T.filter (fun t => ¬ t ⊆ C)).biUnion X ⊆
      C ×ˢ univ.filter (fun u : Fin (2 * r + 4) => ¬ u.val < 4) := by
    intro p hp
    simp only [mem_biUnion, hX, mem_product, mem_filter] at hp
    obtain ⟨t, -, h1, h2⟩ := hp
    simp only [mem_product, mem_filter, mem_univ, true_and]
    refine ⟨h1.2, ?_⟩
    simpa [hC] using h2.2
  have h1 := card_le_card hsub
  rw [card_biUnion hdisj, card_product, card_lt_four, card_not_lt_four,
    sum_congr rfl hXcard, sum_const, smul_eq_mul] at h1
  omega

/-- FC's `erdos_1009.variants.sauer`. -/
theorem sauer_variant : type_of% @_root_.Erdos1009.erdos_1009.variants.sauer := by
  intro r _
  exact ⟨sauer r, edgeSet_ncard r, card_le r⟩

end ErdosSwarm.Erdos1009
