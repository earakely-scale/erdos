import ErdosSwarm.Erdos944Iso

/-!
# Finite witnesses for Erdős #944

In the catalogue definition the set of pairs to delete may be all of `Sym2 V`.
For a graph of chromatic number at least two, this deletion lowers the chromatic number.
The resulting positive `ncard` forces the pair type, and hence the vertex type, to be finite.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- Every witness of chromatic number at least two has a finite vertex type. -/
theorem finite_of_isErdos944 {V : Type u} {G : SimpleGraph V} {k r : ℕ}
    (h : G.IsErdos944 k r) (hk : 2 ≤ k) : Finite V := by
  have critical : G.IsCriticalEdges Set.univ := by
    rw [IsCriticalEdges, deleteEdges_univ, h.1.1]
    have hc : (⊥ : SimpleGraph V).Colorable 1 := colorable_one_iff.mpr rfl
    exact hc.chromaticNumber_le.trans_lt (by exact_mod_cast hk)
  have hpos := Nat.zero_lt_of_lt (h.2 Set.univ critical)
  have : Finite (Sym2 V) := Set.finite_univ_iff.mp (Set.finite_of_ncard_pos hpos)
  exact Finite.of_injective Sym2.diag Sym2.diag_injective

/-- Existence in any prescribed universe is equivalent to existence on a finite ordinal. -/
theorem exists_isErdos944_iff_fin {k r : ℕ} (hk : 2 ≤ k) :
    (∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r) ↔
      ∃ n, ∃ G : SimpleGraph (Fin n), G.IsErdos944 k r := by
  constructor
  · rintro ⟨V, G, hG⟩
    obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp (finite_of_isErdos944 hG hk)
    exact ⟨n, _, isErdos944_of_iso (Iso.map e G) hG⟩
  · rintro ⟨n, G, hG⟩
    exact exists_isErdos944_ulift.{0, u} ⟨Fin n, G, hG⟩

end ErdosSwarm.Erdos944
