import ErdosSwarm.Erdos530Marginal.PopularClique

/-!
# Erdős #530: charging comparisons to edges

Outside a small set of ordered pairs (x,y), if (x,u) is an edge and (y,v) is a
pair of distinct sites with the same label, then both are popular edges.
Each edge and label allow at most 140 L² nonedges and at most θ edges of low load.
The exceptional set includes the reverse of each pair as well.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical

/-- An exceptional set of ordered pairs for the comparison of opposite edges. -/
theorem exists_distance_charge {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (θ : ℕ) :
    ∃ B : Finset (ℕ × ℕ), B.card ≤ 4 * #(adjPairs P.graph P.live) * (140 * L ^ 2 + θ) ∧
      (∀ x y, (x,y) ∈ B → (y,x) ∈ B) ∧
      ∀ x ∈ P.live, ∀ y ∈ P.live, (x,y) ∉ B → ∀ u ∈ P.live, ∀ v ∈ P.live, y ≠ v →
        P.graph.Adj x u → ∀ b, pairLabel b (x,u) = pairLabel b (y,v) →
          u ∈ popularNbrs P.graph P.live θ x ∧ v ∈ popularNbrs P.graph P.live θ y := by
  let G := P.graph
  let U := P.live
  let F := fun (e : ℕ × ℕ) (b : Bool) =>
    (U ×ˢ U).filter fun f => f.1 ≠ f.2 ∧ pairLabel b e = pairLabel b f ∧
      ¬ (G.Adj f.1 f.2 ∧ θ ≤ #(labelEdges G U (b, pairLabel b e)))
  have hf (e : ℕ × ℕ) (b : Bool) : #(F e b) ≤ 140 * L ^ 2 + θ := by
    let N := (U ×ˢ U).filter fun p =>
      p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ pairLabel b p = pairLabel b e
    let E := labelEdges G U (b, pairLabel b e)
    have hn : N.card ≤ 140 * L ^ 2 := card_nonedge_label_le hL hP b _
    by_cases h : θ ≤ E.card
    · refine (card_le_card (t := N) ?_).trans (by omega)
      intro f hm
      obtain ⟨hU,he,hl,hbad⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hU,he,fun a => hbad ⟨a,h⟩,hl.symm⟩
    · refine (card_le_card (t := N ∪ E) ?_).trans ((card_union_le _ _).trans (by omega))
      intro f hm
      obtain ⟨hU,he,hl,-⟩ := mem_filter.mp hm
      by_cases a : G.Adj f.1 f.2
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hU,a⟩,hl.symm⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hU,he,a,hl.symm⟩)
  let S := (adjPairs G U ×ˢ (univ : Finset Bool)).biUnion fun z =>
    (F z.1 z.2).image fun f => (z.1.1, f.1)
  have hs : S.card ≤ #(adjPairs G U) * 2 * (140 * L ^ 2 + θ) := by
    refine (card_biUnion_le_card_mul _ _ (140 * L ^ 2 + θ)
      (fun z _ => card_image_le.trans (hf z.1 z.2))).trans ?_
    simp
  refine ⟨S ∪ S.image Prod.swap, ?_, ?_, ?_⟩
  · have h := card_image_le (s := S) (f := Prod.swap)
    change _ ≤ 4 * #(adjPairs G U) * (140 * L ^ 2 + θ)
    exact (card_union_le _ _).trans (by linarith)
  · intro x y h
    simpa [Prod.ext_iff, or_comm] using h
  intro x hx y hy hout u hu v hv hne a b hl
  have key : G.Adj y v ∧ θ ≤ #(labelEdges G U (b, pairLabel b (x,u))) := by
    by_contra hn
    apply hout
    refine mem_union_left _ (mem_biUnion.mpr ⟨((x,u),b), ?_, ?_⟩)
    · exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hu⟩,a⟩,mem_univ _⟩
    · exact mem_image.mpr ⟨(y,v),mem_filter.mpr ⟨mem_product.mpr ⟨hy,hv⟩,hne,hl,hn⟩,rfl⟩
  exact ⟨mem_filter.mpr ⟨hu,a,b,key.2⟩,mem_filter.mpr ⟨hv,key.1,b,hl ▸ key.2⟩⟩

end ErdosSwarm.Erdos530Marginal
