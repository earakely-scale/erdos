import ErdosSwarm.Erdos91Similarity

/-!
# Uniqueness up to similarity in Erdős #91

The identity, inverse and composition of dilation equivalences make
`Erdos91.DilationEquivSimilar` an equivalence relation. Thus one optimal set
at size `n` suffices to test `Erdos91.UniqueMinimizer n`.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- Similarity is an equivalence relation on finite sets in the plane. -/
theorem dilationEquivSimilar_equivalence : Equivalence DilationEquivSimilar where
  refl A := ⟨DilationEquiv.refl _, Set.image_id _⟩
  symm := by
    rintro A B ⟨f, hf⟩
    exact ⟨f.symm, hf ▸ f.toEquiv.symm_image_image _⟩
  trans := by
    rintro A B C ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f.trans g, ?_⟩
    change (g ∘ f) '' (A : Set ℝ²) = (C : Set ℝ²)
    rw [Set.image_comp, hf, hg]

/-- Given an optimal set `A`, uniqueness up to similarity is equivalent to
every optimal set of the same size being similar to `A`. -/
theorem uniqueMinimizer_iff_of_isOptimal {A : Finset ℝ²} {n : ℕ} (hA : IsOptimal A n) :
    UniqueMinimizer n ↔ ∀ B : Finset ℝ², IsOptimal B n → DilationEquivSimilar A B := by
  constructor
  · exact fun h B hB => h A B hA hB
  · intro h B C hB hC
    exact dilationEquivSimilar_equivalence.trans
      (dilationEquivSimilar_equivalence.symm (h B hB)) (h C hC)

end ErdosSwarm.Erdos91
