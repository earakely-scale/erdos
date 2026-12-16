import Mathlib
import FormalConjectures.ErdosProblems.«184»

/-!
# Erdős #184 `variants.lower_bound`: `K₃,ₙ₋₃` needs `(1 + c) n` cycles and edges

FC `Erdos184.erdos_184.variants.lower_bound` states that, for some `c > 0` and every large `n`,
every decomposition of `K₃,ₙ₋₃` (left part `{0, 1, 2}` of `Fin n`) into cycles and edges has at
least `(1 + c) n` members. We take `c = 1/4` and `n ≥ 48`.

Proof (counting):

* Every right vertex `j` has degree `3`. A cycle member meets `j` in `0` or `2` edges, so the
  three edges at `j` can't all lie in cycle members: some single-edge member contains an edge at
  `j` (`exists_edge_member`). Its only edge has exactly one right endpoint, so there are at least
  `n - 3` single-edge members.
* Every edge of `K₃,ₙ₋₃` has a left endpoint, where a cycle member has degree at most `2`, so a
  cycle member has at most `6` edges (`card_edges_le_six`).
* The members cover the `3 (n - 3)` edges, so `3 (n - 3) ≤ e + 6 c'`, with `e` single-edge and
  `c'` cycle members. With `n - 3 ≤ e` this gives `6 (e + c') ≥ 8 (n - 3)`, and `5 n ≤ 4 (e + c')`
  once `n ≥ 48`.
-/

namespace ErdosSwarm.Erdos184Lower

open Filter SimpleGraph Erdos184

/-- `K₃,ₙ₋₃`, the graph of FC's statement. -/
abbrev K (n : ℕ) : SimpleGraph (Fin n) := fromRel (fun (i j : Fin n) => (i : ℕ) < 3 ∧ 3 ≤ (j : ℕ))

theorem K_adj {n : ℕ} {i j : Fin n} :
    (K n).Adj i j ↔ ((i : ℕ) < 3 ∧ 3 ≤ (j : ℕ)) ∨ ((j : ℕ) < 3 ∧ 3 ≤ (i : ℕ)) := by
  simp only [K, fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun hij => ?_, h⟩
    subst hij
    omega

/-- The edges of a subgraph, as a finset. -/
noncomputable def es {n : ℕ} (H : (K n).Subgraph) : Finset (Sym2 (Fin n)) := by
  classical exact Finset.univ.filter (· ∈ H.edgeSet)

/-- The neighbours of `v` in a subgraph, as a finset. -/
noncomputable def nb {n : ℕ} (H : (K n).Subgraph) (v : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (H.Adj v)

theorem mem_es {n : ℕ} {H : (K n).Subgraph} {e : Sym2 (Fin n)} : e ∈ es H ↔ e ∈ H.edgeSet := by
  classical
  simp [es]

theorem mem_nb {n : ℕ} {H : (K n).Subgraph} {v w : Fin n} : w ∈ nb H v ↔ H.Adj v w := by
  classical
  simp [nb]

/-- In a cycle member (a `2`-regular `H.coe`), every vertex has at most two neighbours, and
exactly two if it has one. -/
theorem card_nb_of_regular {n : ℕ} (H : (K n).Subgraph) [Fintype H.verts]
    {_ : LocallyFinite H.coe} (hreg : H.coe.IsRegularOfDegree 2) (v : Fin n) :
    (nb H v).card = 0 ∨ (nb H v).card = 2 := by
  classical
  by_cases hv : v ∈ H.verts
  · right
    have h1 := hreg ⟨v, hv⟩
    rw [Subgraph.coe_degree] at h1
    rw [← h1, ← Subgraph.finset_card_neighborSet_eq_degree]
    congr 1
    ext w
    simp [mem_nb]
  · left
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact hv ((mem_nb.1 hw).fst_mem)

/-- A single-edge member (`H.coe` has one edge) has at most one edge. -/
theorem edge_eq_of_card_one {n : ℕ} (H : (K n).Subgraph) [Fintype H.verts]
    [Fintype H.coe.edgeSet] (h1 : H.coe.edgeFinset.card = 1) {e e' : Sym2 (Fin n)}
    (he : e ∈ H.edgeSet) (he' : e' ∈ H.edgeSet) : e = e' := by
  induction e using Sym2.ind with
  | _ a b =>
  induction e' using Sym2.ind with
  | _ a' b' =>
  have hab : H.Adj a b := he
  have hab' : H.Adj a' b' := he'
  have m1 : s(⟨a, hab.fst_mem⟩, ⟨b, hab.snd_mem⟩) ∈ H.coe.edgeFinset := by
    rw [mem_edgeFinset]; exact hab
  have m2 : s(⟨a', hab'.fst_mem⟩, ⟨b', hab'.snd_mem⟩) ∈ H.coe.edgeFinset := by
    rw [mem_edgeFinset]; exact hab'
  have := Finset.card_le_one.1 h1.le _ m1 _ m2
  have := congrArg (Sym2.map Subtype.val) this
  simpa using this

theorem card_es_le_one {n : ℕ} (H : (K n).Subgraph) [Fintype H.verts]
    {_ : Fintype H.coe.edgeSet} (h1 : H.coe.edgeFinset.card = 1) : (es H).card ≤ 1 :=
  Finset.card_le_one.2 fun _ ha _ hb => edge_eq_of_card_one H h1 (mem_es.1 ha) (mem_es.1 hb)

/-- A cycle member has at most `6` edges: each edge has a left endpoint `i < 3`, where the
member has at most two neighbours. -/
theorem card_es_le_six {n : ℕ} (hn : 3 ≤ n) (H : (K n).Subgraph)
    (hnb : ∀ v, (nb H v).card = 0 ∨ (nb H v).card = 2) : (es H).card ≤ 6 := by
  classical
  let ι : Fin 3 → Fin n := Fin.castLE hn
  have hsub : es H ⊆ (Finset.univ : Finset (Fin 3)).biUnion
      (fun i => (nb H (ι i)).image (fun w => s(ι i, w))) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
    have hab : H.Adj a b := mem_es.1 he
    have hK := K_adj.1 (H.adj_sub hab)
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, mem_nb, true_and]
    rcases hK with h | h
    · exact ⟨⟨a, h.1⟩, b, hab, rfl⟩
    · exact ⟨⟨b, h.1⟩, a, hab.symm, Sym2.eq_swap⟩
  calc (es H).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin 3, ((nb H (ι i)).image (fun w => s(ι i, w))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin 3, 2 := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.card_image_le).trans ?_
      rcases hnb (ι i) with h | h <;> omega
    _ = 6 := by simp

/-- Every member is a single-edge member or has all its vertex degrees in `{0, 2}`. -/
theorem cycle_or_edge {n : ℕ} (H : (K n).Subgraph) [Fintype H.verts]
    (h : IsCycleOrEdge H.coe) :
    (es H).card ≤ 1 ∨ ∀ v, (nb H v).card = 0 ∨ (nb H v).card = 2 := by
  unfold IsCycleOrEdge at h
  rcases h with ⟨_, hreg⟩ | h1
  · exact Or.inr (card_nb_of_regular H hreg)
  · exact Or.inl (card_es_le_one H h1)

/-- `{0, 1, 2}` has three elements. -/
theorem card_left {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter (fun w : Fin n => (w : ℕ) < 3)).card = 3 := by
  have : Finset.univ.filter (fun w : Fin n => (w : ℕ) < 3) =
      Finset.image (Fin.castLE hn) (Finset.univ : Finset (Fin 3)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hw
      exact ⟨⟨w, hw⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      simp
  rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective hn)]
  simp

/-- The right part has `n - 3` elements. -/
theorem card_right {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter (fun w : Fin n => ¬ (w : ℕ) < 3)).card = n - 3 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun w : Fin n => (w : ℕ) < 3)
  rw [card_left hn, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Parity: every right vertex `j` lies on an edge of a single-edge member. -/
theorem exists_edge_member {n : ℕ} (D : Finset (K n).Subgraph)
    (hD : ∀ H ∈ D, (es H).card ≤ 1 ∨ ∀ v, (nb H v).card = 0 ∨ (nb H v).card = 2)
    (hdec : IsDecomposition (K n) D) (hn : 3 ≤ n) (j : Fin n) (hj : ¬ (j : ℕ) < 3) :
    ∃ H ∈ D, (es H).card ≤ 1 ∧ ∃ w, H.Adj j w := by
  classical
  by_contra hcon
  push Not at hcon
  have hunion : D.biUnion (fun H => nb H j) =
      Finset.univ.filter (fun w : Fin n => (w : ℕ) < 3) := by
    ext w
    simp only [Finset.mem_biUnion, mem_nb, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨H, _, hH⟩
      have := K_adj.1 (H.adj_sub hH)
      omega
    · intro hw
      have hK : (K n).Adj j w := K_adj.2 (Or.inr ⟨hw, by omega⟩)
      have : s(j, w) ∈ ⋃ H ∈ D, H.edgeSet := by rw [hdec.2]; exact hK
      simp only [Set.mem_iUnion] at this
      obtain ⟨H, hH, he⟩ := this
      exact ⟨H, hH, he⟩
  have hdisj : ∀ H ∈ D, ∀ H' ∈ D, H ≠ H' → Disjoint (nb H j) (nb H' j) := by
    intro H hH H' hH' hne
    rw [Finset.disjoint_left]
    intro w hw hw'
    have := hdec.1 (Finset.mem_coe.2 hH) (Finset.mem_coe.2 hH') hne
    exact Set.disjoint_left.1 this (show s(j, w) ∈ H.edgeSet from mem_nb.1 hw)
      (show s(j, w) ∈ H'.edgeSet from mem_nb.1 hw')
  have hcard := Finset.card_biUnion hdisj
  rw [hunion, card_left hn] at hcard
  have heven : Even (∑ H ∈ D, (nb H j).card) := by
    apply Finset.even_sum
    intro H hH
    rcases hD H hH with h1 | h2
    · have : nb H j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact hcon H hH h1 w (mem_nb.1 hw)
      rw [this]
      simp
    · rcases h2 j with h | h <;> rw [h] <;> decide
  rw [← hcard] at heven
  exact absurd heven (by decide)

/-- FC `erdos_184.variants.lower_bound`, with `c = 1/4`. -/
theorem lower_bound : type_of% @_root_.Erdos184.erdos_184.variants.lower_bound := by
  classical
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 48] with n hn
  intro G D hD hdec
  have hn3 : 3 ≤ n := by omega
  have hD' : ∀ H ∈ D, (es H).card ≤ 1 ∨ ∀ v, (nb H v).card = 0 ∨ (nb H v).card = 2 :=
    fun H hH => cycle_or_edge H (hD H hH)
  set E := D.filter (fun H => (es H).card ≤ 1) with hEdef
  set C := D.filter (fun H => ¬ (es H).card ≤ 1) with hCdef
  have hDC : E.card + C.card = D.card := Finset.card_filter_add_card_filter_not _
  -- the members cover the `3 (n - 3)` edges
  have hcover : 3 * (n - 3) ≤ ∑ H ∈ D, (es H).card := by
    have hsub : (K n).edgeFinset ⊆ D.biUnion es := by
      intro e he
      rw [mem_edgeFinset] at he
      have : e ∈ ⋃ H ∈ D, H.edgeSet := by rw [hdec.2]; exact he
      simp only [Set.mem_iUnion] at this
      obtain ⟨H, hH, he'⟩ := this
      exact Finset.mem_biUnion.2 ⟨H, hH, mem_es.2 he'⟩
    have hlow : 3 * (n - 3) ≤ (K n).edgeFinset.card := by
      have hprod := Finset.card_product (Finset.univ.filter (fun w : Fin n => (w : ℕ) < 3))
        (Finset.univ.filter (fun w : Fin n => ¬ (w : ℕ) < 3))
      rw [card_left hn3, card_right hn3] at hprod
      rw [← hprod]
      apply Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => s(p.1, p.2))
      · intro p hp
        simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_prod, Set.mem_ofPred_eq] at hp
        simp only [Finset.mem_coe, mem_edgeFinset, mem_edgeSet]
        exact K_adj.2 (Or.inl ⟨hp.1, by omega⟩)
      · intro p hp q hq hpq
        simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_prod, Set.mem_ofPred_eq] at hp hq
        simp only [Sym2.eq_iff] at hpq
        rcases hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext h1 h2
        · exfalso
          rw [h1] at hp
          omega
    calc 3 * (n - 3) ≤ (K n).edgeFinset.card := hlow
      _ ≤ (D.biUnion es).card := Finset.card_le_card hsub
      _ ≤ ∑ H ∈ D, (es H).card := Finset.card_biUnion_le
  have hsplit : ∑ H ∈ D, (es H).card = ∑ H ∈ E, (es H).card + ∑ H ∈ C, (es H).card :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hE : ∑ H ∈ E, (es H).card ≤ E.card := by
    calc _ ≤ ∑ _H ∈ E, 1 := Finset.sum_le_sum (fun H hH => (Finset.mem_filter.1 hH).2)
      _ = E.card := by simp
  have hC : ∑ H ∈ C, (es H).card ≤ 6 * C.card := by
    calc _ ≤ ∑ _H ∈ C, 6 := by
          apply Finset.sum_le_sum
          intro H hH
          obtain ⟨hHD, hne⟩ := Finset.mem_filter.1 hH
          rcases hD' H hHD with h | h
          · exact absurd h hne
          · exact card_es_le_six hn3 H h
      _ = 6 * C.card := by simp [mul_comm]
  -- every right vertex gives its own single-edge member
  have hright : n - 3 ≤ E.card := by
    have hex := fun (j : Fin n) (hj : ¬ (j : ℕ) < 3) => exists_edge_member D hD' hdec hn3 j hj
    choose! f hf using hex
    rw [← card_right hn3]
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      exact Finset.mem_filter.2 ⟨(hf j hj).1, (hf j hj).2.1⟩
    · intro j hj j' hj' hjj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
      obtain ⟨-, -, w, hw⟩ := hf j hj
      obtain ⟨-, h1, w', hw'⟩ := hf j' hj'
      rw [hjj] at hw
      have heq : s(j, w) = s(j', w') :=
        Finset.card_le_one.1 h1 _ (mem_es.2 hw) _ (mem_es.2 hw')
      have hw'K := K_adj.1 ((f j').adj_sub hw')
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exfalso
        rw [h] at hj
        omega
  have hfin : 5 * n ≤ 4 * D.card := by omega
  have hR : (5 : ℝ) * n ≤ 4 * D.card := by exact_mod_cast hfin
  linarith

end ErdosSwarm.Erdos184Lower
