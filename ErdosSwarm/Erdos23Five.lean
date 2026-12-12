import FormalConjectures.ErdosProblems.«23»

/-!
# Erdős #23 on five vertices

An independent triple gives one side of a cut. Only the two vertices on the other side
can contribute a missing edge. If there is no independent triple, fix a vertex and take
its neighbors as one side. They are independent since the graph is triangle-free, and all
edges at the fixed vertex cross the cut. The other vertices on its side form a clique,
since a nonadjacent pair would give an independent triple with the fixed vertex. This
clique has at most two vertices.
-/

namespace ErdosSwarm.Erdos23

open Finset SimpleGraph

/-- If one side of a cut is independent and all edges within the other side are supported on
at most two vertices, the cut misses at most one edge. -/
private theorem bipartite_of_cut {V : Type*} [Fintype V] (G : SimpleGraph V)
    {s : Set V} {t : Finset V} (hs : G.IsIndepSet s) (ht : t.card ≤ 2)
    (hcover : ∀ ⦃x y⦄, G.Adj x y → x ∉ s → y ∉ s → x ∈ t) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeSet \ H.edgeSet).ncard ≤ 1 := by
  classical
  let H := G.between s sᶜ
  let D := G \ H
  have hsupport : D.support ⊆ (t : Set V) := by
    rintro x ⟨y, hxy⟩
    obtain ⟨h, hmiss⟩ := (sdiff_adj G H x y).mp hxy
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · exact (hs hx hy h.ne h).elim
      · exact (hmiss (between_adj.mpr ⟨h, Or.inl ⟨hx, hy⟩⟩)).elim
    · apply hcover h hx
      intro hy
      exact hmiss (between_adj.mpr ⟨h, Or.inr ⟨hx, hy⟩⟩)
  refine ⟨H, between_le, between_isBipartite disjoint_compl_right, ?_⟩
  have hsize := card_edgeFinset_induce_of_support_subset hsupport
  have hmax := (D.induce (t : Set V)).card_edgeFinset_le_card_choose_two
  simp only [← Set.ncard_coe_finset, coe_edgeFinset] at hsize hmax
  rw [← edgeSet_sdiff]
  change D.edgeSet.ncard ≤ 1
  rw [← hsize]
  exact hmax.trans (by simpa using Nat.choose_le_choose 2 ht)

/-- Every triangle-free graph on five vertices has a bipartite subgraph missing at most one
edge. -/
theorem n1 : type_of% @_root_.Erdos23.erdos_23.variants.n1 := by
  classical
  intro G hG
  simp only [← Set.ncard_coe_finset, coe_sdiff, coe_edgeFinset]
  by_cases hc : Gᶜ.CliqueFree 3
  · let t := Gᶜ.neighborFinset 0
    have ht : G.IsClique (t : Set (Fin 5)) := by
      simpa [t] using Gᶜ.isIndepSet_neighborSet_of_triangleFree hc 0
    have hcard : t.card ≤ 2 := by
      by_contra! h
      obtain ⟨a, ha, hsize⟩ := exists_subset_card_eq (show 3 ≤ t.card from h)
      exact hG a ⟨ht.subset (coe_subset.mpr ha), hsize⟩
    apply bipartite_of_cut G (G.isIndepSet_neighborSet_of_triangleFree hG 0) hcard
    intro x y hxy hx hy
    apply (Gᶜ.mem_neighborFinset 0 x).mpr
    refine (G.compl_adj 0 x).mpr ⟨?_, hx⟩
    rintro rfl
    exact hy hxy
  · obtain ⟨s, hs⟩ : ∃ s, Gᶜ.IsNClique 3 s := by
      simpa only [CliqueFree, not_forall, not_not] using hc
    have hind := (G.isNClique_compl).mp hs
    apply bipartite_of_cut G (t := sᶜ) hind.isIndepSet
    · simp [Finset.card_compl, hind.card_eq]
    · intro _ _ _ hx _
      exact Finset.mem_compl.mpr hx

end ErdosSwarm.Erdos23
