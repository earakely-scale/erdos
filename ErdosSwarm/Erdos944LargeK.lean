import ErdosSwarm.Erdos944Criterion

/-!
# A finite graph criterion for Erdős #944

On `q * m + 1` vertices, a bound of `q` on the size of each colour class rules out
an `m`-colouring. Applying this count after each deletion of at most `r` edges gives
the edge-criticality bound used in the large-`k` variant of Erdős #944.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.LargeK

universe u

/-- Cardinality, independence after edge deletion, and colourability after vertex deletion. -/
def Hyp944 {V : Type u} (G : SimpleGraph V) (q m r : ℕ) : Prop :=
  Nat.card V = q * m + 1 ∧
  (∀ E : Set (Sym2 V), E.ncard ≤ r → ∀ s : Finset V,
    (G.deleteEdges E).IsIndepSet (s : Set V) → s.card ≤ q) ∧
  ∀ v : V, (G.induce {v}ᶜ).Colorable m

/-- The hypotheses give chromatic number `m + 1`, criticality of every vertex, and
more than `r` edges in every critical edge set. -/
theorem isErdos944_of_hyp944 {V : Type u} [Finite V] {G : SimpleGraph V} {q m r : ℕ}
    (h : Hyp944 G q m r) : G.IsErdos944 (m + 1) r := by
  let _ := Fintype.ofFinite V
  obtain ⟨hcard, hindep, hcol⟩ := h
  rw [Nat.card_eq_fintype_card] at hcard
  have hlt : q * m < Fintype.card V := by omega
  have hdel (E : Set (Sym2 V)) (hE : E.ncard ≤ r) : ¬ (G.deleteEdges E).Colorable m :=
    not_colorable_of_indep_le _ (hindep E hE) hlt
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hχ : G.chromaticNumber = (m + 1 : ℕ) := by
    rw [Nat.cast_add_one, chromaticNumber_eq_iff_colorable_not_colorable]
    refine ⟨colorable_succ_of_induce_compl G v₀ (hcol v₀), ?_⟩
    simpa only [deleteEdges_empty] using hdel ∅ (by simp)
  refine ⟨⟨hχ, fun v => ?_⟩, fun E hcrit => ?_⟩
  · show ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber
      < (⊤ : G.Subgraph).coe.chromaticNumber
    rw [chromaticNumber_congr Subgraph.topIso, hχ]
    calc
      ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber ≤ (m : ℕ∞) :=
        ((hcol v).of_hom (deleteVertsHom G v)).chromaticNumber_le
      _ < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
  · apply lt_of_not_ge
    intro hsmall
    rw [IsCriticalEdges, hχ] at hcrit
    exact hcrit.not_ge <|
      (le_chromaticNumber_iff_not_colorable (Nat.succ_ne_zero m)).2 (hdel E hsmall)

/-- If every `q + 1` vertices span more than `r` edges, deleting at most `r` edges
leaves every independent set of size at most `q`. -/
theorem indep_le_of_edges {V : Type u} [Finite V] (G : SimpleGraph V) (q r : ℕ)
    (hedges : ∀ s : Finset V, s.card = q + 1 →
      r < (G.edgeSet ∩ {e : Sym2 V | ∀ x ∈ e, x ∈ s}).ncard)
    (E : Set (Sym2 V)) (hE : E.ncard ≤ r) (s : Finset V)
    (hs : (G.deleteEdges E).IsIndepSet (s : Set V)) : s.card ≤ q := by
  by_contra! hsize
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hsize)
  apply (hedges t ht).not_ge
  refine (Set.ncard_le_ncard ?_).trans hE
  intro e he
  by_contra hkeep
  have hkept : e ∈ (G.deleteEdges E).edgeSet := by
    rw [edgeSet_deleteEdges]
    exact ⟨he.1, hkeep⟩
  obtain ⟨x, hxs, hxe⟩ := IsIndepSet.nonempty_mem_compl_mem_edge (G.deleteEdges E) hs hkept
  exact hxs (hts (he.2 x hxe))

end ErdosSwarm.Erdos944.LargeK
