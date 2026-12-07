import FormalConjectures.ErdosProblems.«944»

/-!
# Graph isomorphisms and Erdős #944

Relabeling the vertices preserves the chromatic number after deleting a vertex or a set of
edges. This transports witnesses of `IsErdos944` between isomorphic graphs and to higher
universes.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u v

private theorem isCriticalVertex_iff_induce_compl {V : Type u} (G : SimpleGraph V) (v : V) :
    (⊤ : G.Subgraph).IsCriticalVertex v ↔
      (G.induce {v}ᶜ).chromaticNumber < G.chromaticNumber := by
  simp only [Subgraph.IsCriticalVertex, Subgraph.IsCriticalVerts,
    chromaticNumber_congr Subgraph.topIso, Subgraph.deleteVerts, ← induce_eq_coe_induce_top,
    Subgraph.verts_top]
  rw [Set.compl_eq_univ_sdiff]
  rfl

/-- An isomorphic graph witnesses the same chromatic number and critical-edge bound. -/
theorem isErdos944_of_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {k r : ℕ} (e : G ≃g H) (h : G.IsErdos944 k r) : H.IsErdos944 k r := by
  obtain ⟨⟨hchrom, hvertex⟩, hedges⟩ := h
  have hχ := chromaticNumber_congr e
  refine ⟨⟨hχ.symm.trans hchrom, fun w => ?_⟩, fun edges hcrit => ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective w
    have away : Set.BijOn e ({v}ᶜ : Set V) ({e v}ᶜ : Set W) :=
      (Set.bijOn_singleton.mpr rfl).compl e.bijective
    rw [isCriticalVertex_iff_induce_compl, ← chromaticNumber_congr (e.induce away), ← hχ]
    exact (isCriticalVertex_iff_induce_compl G v).mp (hvertex v)
  · rw [← Set.ncard_image_of_injective edges (Sym2.map.injective e.symm.injective)]
    apply hedges
    let f : G.deleteEdges (Sym2.map e.symm '' edges) →g H.deleteEdges edges :=
      { toFun := e
        map_rel' := by
          intro x y hxy
          obtain ⟨hadj, hkeep⟩ := deleteEdges_adj.mp hxy
          refine deleteEdges_adj.mpr ⟨e.map_rel_iff.mpr hadj, fun hmem => ?_⟩
          exact hkeep ⟨s(e x, e y), hmem, by simp⟩ }
    calc
      (G.deleteEdges _).chromaticNumber ≤ (H.deleteEdges edges).chromaticNumber :=
        chromaticNumber_mono_of_hom f
      _ < H.chromaticNumber := hcrit
      _ = G.chromaticNumber := hχ.symm

/-- The Erdős #944 predicate is invariant under graph isomorphism. -/
theorem isErdos944_iff_of_iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {k r : ℕ} (e : G ≃g H) : G.IsErdos944 k r ↔ H.IsErdos944 k r :=
  ⟨isErdos944_of_iso e, isErdos944_of_iso e.symm⟩

/-- A witness in one universe gives a witness in every higher universe by lifting its vertices. -/
theorem exists_isErdos944_ulift {k r : ℕ}
    (h : ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r) :
    ∃ (V : Type (max u v)) (G : SimpleGraph V), G.IsErdos944 k r := by
  obtain ⟨V, G, hG⟩ := h
  exact ⟨ULift.{v} V, G.comap Equiv.ulift, isErdos944_of_iso (Iso.comap Equiv.ulift G).symm hG⟩

end ErdosSwarm.Erdos944
