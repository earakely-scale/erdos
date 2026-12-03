import ErdosSwarm.Erdos530Gap.Kernel

/-!
# Deletions outside a vertex-cover kernel

The deterministic estimate in §3 of `experiments/erdos530/upper-canonical-deletion/NOTES.md`
uses a single kernel for every deletion set. The vertices of the kernel outside a surviving
independent set still cover the induced graph on the kernel.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset SimpleGraph

/-- Complementation takes a maximum independent set to a minimum vertex cover. -/
private theorem indepNum_add_vertexCoverNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum + G.vertexCoverNum.toNat = Fintype.card V := by
  classical
  obtain ⟨I, hI, hIcard⟩ := G.exists_isNIndepSet_indepNum
  have hc : G.IsVertexCover (↑(Iᶜ) : Set V) := by
    simpa only [coe_compl, isVertexCover_compl] using hI
  have hmin : G.vertexCoverNum.toNat ≤ (Iᶜ).card :=
    ENat.toNat_le_of_le_natCast (by
      simpa only [Set.encard_coe_eq_coe_finsetCard] using hc.vertexCoverNum_le)
  obtain ⟨C, hCcard, hC⟩ := G.vertexCoverNum_exists
  have hi : G.IsIndepSet (↑(C.toFinsetᶜ) : Set V) := by
    simpa only [coe_compl, Set.coe_toFinset, isIndepSet_compl_iff_isVertexCover] using hC
  have hmax := hi.card_le_indepNum
  rw [Set.encard_eq_coe_toFinset_card C] at hCcard
  have hsize : C.toFinset.card = G.vertexCoverNum.toNat := by
    simpa using congrArg ENat.toNat hCcard
  have := card_compl_add_card I
  have := card_compl_add_card C.toFinset
  omega

/-- One kernel of size at most twice the cover number works for every deletion set.
Each deleted vertex outside the kernel lowers the upper bound on a surviving independent
set by one. -/
theorem exists_deletion_kernel (G : SimpleGraph ℕ) (U : Finset ℕ) :
    ∃ W ⊆ U, W.card ≤ 2 * (U.card - (G.induce (U : Set ℕ)).indepNum) ∧
      ∀ D J : Finset ℕ, J ⊆ U \ D → G.IsIndepSet (J : Set ℕ) →
        J.card + (D ∩ (U \ W)).card ≤ (G.induce (U : Set ℕ)).indepNum := by
  classical
  let H := G.induce (U : Set ℕ)
  obtain ⟨K, hsmall, hkernel⟩ := exists_vertexCover_kernel H
  let W := K.map (Function.Embedding.subtype _)
  have hsum : H.indepNum + H.vertexCoverNum.toNat = U.card := by
    exact (indepNum_add_vertexCoverNum H).trans (Fintype.card_coe U)
  refine ⟨W, K.map_subtype_subset, ?_, ?_⟩
  · change W.card ≤ 2 * (U.card - H.indepNum)
    simpa only [W, card_map, ← hsum, Nat.add_sub_cancel_left] using hsmall
  intro D J hJ hind
  let outside := D ∩ (U \ W)
  have hdisj : Disjoint J outside := disjoint_left.mpr fun _ hx ha =>
    (mem_sdiff.mp (hJ hx)).2 (mem_inter.mp ha).1
  have hsub : J ∪ outside ⊆ U :=
    union_subset (hJ.trans sdiff_subset) (inter_subset_right.trans sdiff_subset)
  -- The kernel vertices outside J form a cover disjoint from J and the outside deletions.
  let e : (H.induce (K : Set U)) ↪g G :=
    (Embedding.induce (K : Set U)).trans (Embedding.induce (U : Set ℕ))
  have hc := (isVertexCover_compl.mpr hind).preimage e
  have hmap : Set.MapsTo e (e ⁻¹' (J : Set ℕ)ᶜ) (↑(U \ (J ∪ outside)) : Set ℕ) := by
    intro v hv
    have hvW : e v ∈ W := mem_map_of_mem _ v.property
    exact mem_sdiff.mpr ⟨v.val.property, fun hx => (mem_union.mp hx).elim hv
      (fun ha => (mem_sdiff.mp (mem_inter.mp ha).2).2 hvW)⟩
  have hbound : H.vertexCoverNum.toNat ≤ (U \ (J ∪ outside)).card := by
    apply ENat.toNat_le_of_le_natCast
    rw [← hkernel, ← Set.encard_coe_eq_coe_finsetCard]
    exact hc.vertexCoverNum_le.trans (Set.encard_le_encard_of_injOn hmap e.injective.injOn)
  have hcount := card_sdiff_add_card_eq_card hsub
  rw [card_union_of_disjoint hdisj] at hcount
  change J.card + outside.card ≤ H.indepNum
  omega

end ErdosSwarm.Erdos530Gap
