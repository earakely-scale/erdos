import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Order.Minimal

/-!
# A small induced subgraph preserving the vertex cover number

The graph lemma in §3 of `experiments/erdos530/upper-canonical-deletion/NOTES.md` is the
Erdős–Gallai vertex-cover witness theorem. Here we prove it by choosing a minimal vertex set
preserving the cover number. Every vertex in this induced graph belongs to a minimum cover.
The union of minimum covers has at most twice the minimum cover size.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset SimpleGraph

variable {V : Type*}

private lemma exists_minimum_cover (G : SimpleGraph V) [Fintype V] :
    ∃ C : Finset V, G.IsVertexCover C ∧ C.card = G.vertexCoverNum.toNat := by
  classical
  obtain ⟨s, hs, hc⟩ := G.vertexCoverNum_exists
  rw [Set.encard_eq_coe_toFinset_card s] at hs
  exact ⟨s.toFinset, by simpa using hc, by simpa using congrArg ENat.toNat hs⟩

private lemma minimum_le_card {G : SimpleGraph V} {C : Finset V} (hc : G.IsVertexCover C) :
    G.vertexCoverNum.toNat ≤ C.card :=
  ENat.toNat_le_of_le_natCast (by simpa using hc.vertexCoverNum_le)

/-- If every vertex belongs to a minimum cover, the graph has at most twice that many vertices. -/
private lemma card_le_twice_of_mem_minimum_cover (G : SimpleGraph V) [Fintype V]
    (h : ∀ v : V, ∃ C : Finset V, v ∈ C ∧ G.IsVertexCover C ∧ C.card = G.vertexCoverNum.toNat) :
    Fintype.card V ≤ 2 * G.vertexCoverNum.toNat := by
  classical
  -- For a family of covers with union U and intersection I, every neighbor of a vertex
  -- outside U lies in I.
  let P (U : Finset V) := ∃ I ⊆ U, U.card + I.card ≤ 2 * G.vertexCoverNum.toNat ∧
    ∀ ⦃x y : V⦄, G.Adj x y → x ∈ U ∨ y ∈ I
  obtain ⟨C₀, hc₀, hsize₀⟩ := exists_minimum_cover G
  obtain ⟨U, hU⟩ := exists_maximal_of_wellFoundedGT P
    ⟨C₀, C₀, Subset.rfl, by omega, hc₀⟩
  obtain ⟨I, hIU, hsize, hedge⟩ := hU.prop
  have hfull : U = univ := eq_univ_of_forall fun v => by
    obtain ⟨C, hv, hc, hcard⟩ := h v
    -- Since I ∪ (U ∩ C) is a cover, |U ∪ C| - |U| is at most |I| - |I ∩ C|.
    have hcover : G.IsVertexCover (↑(I ∪ (U ∩ C)) : Set V) := by
      intro x y hxy
      have h₁ := hedge hxy
      have h₂ := hedge hxy.symm
      have h₃ := hc hxy
      simp only [mem_coe, mem_union, mem_inter] at h₃ ⊢
      tauto
    have hnext : P (U ∪ C) := by
      refine ⟨I ∩ C, inter_subset_right.trans subset_union_right, ?_, ?_⟩
      · have hcount := card_union_add_card_inter I (U ∩ C)
        rw [← inter_assoc, inter_eq_left.mpr hIU] at hcount
        have := card_union_add_card_inter U C
        have := minimum_le_card hcover
        omega
      · intro x y hxy
        have h₁ := hedge hxy
        have h₂ := hc hxy
        simp only [mem_coe, mem_union, mem_inter] at h₂ ⊢
        tauto
    exact hU.2 hnext subset_union_left (mem_union_right U hv)
  simpa only [hfull, card_univ] using (show U.card ≤ 2 * G.vertexCoverNum.toNat by omega)

/-- When deleting a vertex decreases the cover number, adding it to a minimum cover of the
smaller graph gives a minimum cover of the original induced graph. -/
private lemma exists_minimum_cover_mem_of_erase (G : SimpleGraph V) [DecidableEq V]
    (W : Finset V) (v : W)
    (hlt : (G.induce (W.erase v.val : Set V)).vertexCoverNum.toNat <
      (G.induce (W : Set V)).vertexCoverNum.toNat) :
    ∃ C : Finset W, v ∈ C ∧ (G.induce (W : Set V)).IsVertexCover C ∧
      C.card = (G.induce (W : Set V)).vertexCoverNum.toNat := by
  classical
  let e := Set.embeddingOfSubset (W.erase v.val : Set V) (W : Set V) (erase_subset _ _)
  obtain ⟨D, hD, hcard⟩ := exists_minimum_cover (G.induce (W.erase v.val : Set V))
  let C := insert v (D.map e)
  have hc : (G.induce (W : Set V)).IsVertexCover C := by
    intro x y hxy
    by_cases hx : x = v
    · simp [C, hx]
    by_cases hy : y = v
    · simp [C, hy]
    let x' : ↥(W.erase v.val) := ⟨x, mem_erase.mpr ⟨fun h => hx (Subtype.ext h), x.prop⟩⟩
    let y' : ↥(W.erase v.val) := ⟨y, mem_erase.mpr ⟨fun h => hy (Subtype.ext h), y.prop⟩⟩
    exact (hD (v := x') (w := y') hxy).imp
      (fun h => mem_insert_of_mem (mem_map_of_mem e h))
      (fun h => mem_insert_of_mem (mem_map_of_mem e h))
  refine ⟨C, mem_insert_self _ _, hc, le_antisymm ?_ (minimum_le_card hc)⟩
  calc C.card ≤ (D.map e).card + 1 := card_insert_le _ _
    _ ≤ _ := by simpa only [card_map, hcard] using Nat.succ_le_of_lt hlt

/-- A finite graph of vertex cover number `t` has an induced subgraph on at most `2 * t`
vertices with the same vertex cover number. -/
theorem exists_vertexCover_kernel (G : SimpleGraph V) [Fintype V] :
    ∃ W : Finset V, W.card ≤ 2 * G.vertexCoverNum.toNat ∧
      (G.induce (W : Set V)).vertexCoverNum = G.vertexCoverNum := by
  classical
  let size (W : Finset V) := (G.induce (W : Set V)).vertexCoverNum.toNat
  have hfull : G.vertexCoverNum.toNat ≤ size univ := by
    dsimp only [size]
    rw [coe_univ, vertexCoverNum_congr G.induceUnivIso]
  obtain ⟨W, hW⟩ := exists_minimal_of_wellFoundedLT
    (fun W : Finset V => G.vertexCoverNum.toNat ≤ size W) ⟨univ, hfull⟩
  have hsize : size W = G.vertexCoverNum.toNat := le_antisymm
    (ENat.toNat_le_toNat (Embedding.induce (W : Set V)).isContained.vertexCoverNum_le_vertexCoverNum
      vertexCoverNum_ne_top_of_finite) hW.prop
  have hcard := card_le_twice_of_mem_minimum_cover (G.induce (W : Set V)) fun v =>
    exists_minimum_cover_mem_of_erase G W v
      ((lt_of_not_ge (hW.not_prop_of_lt (erase_ssubset v.prop))).trans_le hW.prop)
  refine ⟨W, ?_, ?_⟩
  · rw [← Fintype.card_coe W, ← hsize]
    exact hcard
  · simpa only [size, ENat.natCast_toNat vertexCoverNum_ne_top_of_finite] using
      congrArg (fun n : ℕ => (n : ℕ∞)) hsize

end ErdosSwarm.Erdos530Gap
