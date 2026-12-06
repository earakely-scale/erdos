import ErdosSwarm.Erdos955BoundedDecreases

/-!
# Images of large aliquot decreases

For a bijective aliquot domain `P`, let `J_B` be the images of the inputs
`n ∈ P` with `B * s n < n`. If `P` fails to have natural density zero, one
density-zero subset of `P` has an image of positive upper density. For every
`B ≥ 1` the part of this image outside `J_B` has density zero. Thus every
`J_B` has upper density at least that of the image of this single subset.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)

/-- Outputs of aliquot steps from `P` whose input strictly exceeds `B` times the output. -/
def aliquotLargeDecreaseImage (P : Set ℕ) (B : ℕ) : Set ℕ :=
  s '' {n ∈ P | B * s n < n}

private theorem hasDensity_zero_subset {A S : Set ℕ} (h : A ⊆ S) (hz : S.HasDensity 0) :
    A.HasDensity 0 :=
  tendsto_const_nhds.squeeze hz (fun _ => by positivity) (partialDensity_mono_nat h)

/-- Outside the image of the large decreases, the image of a density-zero
subset of `P` has density zero at each fixed threshold. -/
theorem hasDensity_zero_image_sdiff_aliquotLargeDecreaseImage {A P : Set ℕ} (hAP : A ⊆ P)
    (hA : A.HasDensity 0) {B : ℕ} (hB : 1 ≤ B) :
    ((s '' A) \ aliquotLargeDecreaseImage P B).HasDensity 0 := by
  let C := A ∩ {n | n ≤ B * s n}
  have hC : C.HasDensity 0 := hasDensity_zero_subset Set.inter_subset_left hA
  apply hasDensity_zero_subset _ (hasDensity_zero_image_s_of_bounded_decrease hB
    (A := C) Set.inter_subset_right hC)
  rintro _ ⟨⟨n, hn, rfl⟩, hout⟩
  exact ⟨n, ⟨hn, le_of_not_gt fun h => hout ⟨n, ⟨hAP hn, h⟩, rfl⟩⟩, rfl⟩

/-- If a bijective aliquot domain fails to have density zero, the upper
density of the large-decrease images has a positive lower bound independent of `B`. -/
theorem exists_pos_le_upperDensity_aliquotLargeDecreaseImage {P : Set ℕ} (hP : Set.BijOn s P P)
    (hn : ¬ P.HasDensity 0) :
    ∃ δ > (0 : ℝ), ∀ B : ℕ, 1 ≤ B → δ ≤ (aliquotLargeDecreaseImage P B).upperDensity := by
  have h := mt (hasDensity_zero_iff_image_of_aliquot_bijOn hP).2 hn
  push Not at h
  obtain ⟨A, hAP, hA, himage⟩ := h
  have hpos : 0 < (s '' A).upperDensity := by
    apply lt_of_not_ge
    intro hle
    exact himage (tendsto_of_le_liminf_of_limsup_le ((s '' A).lowerDensity_nonneg _) hle
      (isBoundedUnder_of ⟨1, (s '' A).partialDensity_le_one Set.univ⟩)
      (isBoundedUnder_of ⟨0, fun _ => by positivity⟩))
  refine ⟨(s '' A).upperDensity, hpos, fun B hB => ?_⟩
  have hz : ((s '' A) \ aliquotLargeDecreaseImage P B).upperDensity = 0 :=
    (hasDensity_zero_image_sdiff_aliquotLargeDecreaseImage hAP hA hB).limsup_eq
  have hcover : s '' A ⊆
      aliquotLargeDecreaseImage P B ∪ ((s '' A) \ aliquotLargeDecreaseImage P B) := by
    rw [Set.union_sdiff_self]
    exact Set.subset_union_right
  simpa only [hz, add_zero] using upperDensity_le_add_of_subset_union hcover

/-- A bijective aliquot domain has natural density zero exactly when its
large-decrease images have arbitrarily small upper natural density. -/
theorem hasDensity_zero_iff_aliquotLargeDecreaseImage {P : Set ℕ} (hP : Set.BijOn s P P) :
    P.HasDensity 0 ↔ ∀ ε > (0 : ℝ), ∃ B : ℕ, 1 ≤ B ∧
      (aliquotLargeDecreaseImage P B).upperDensity < ε := by
  constructor
  · intro hz ε hε
    have hsub : aliquotLargeDecreaseImage P 1 ⊆ P := by
      rintro _ ⟨n, hn, rfl⟩
      exact hP.mapsTo hn.1
    have hzJ : (aliquotLargeDecreaseImage P 1).upperDensity = 0 :=
      (hasDensity_zero_subset hsub hz).limsup_eq
    exact ⟨1, le_rfl, hzJ.trans_lt hε⟩
  · intro h
    by_contra hn
    obtain ⟨δ, hδ, hlower⟩ := exists_pos_le_upperDensity_aliquotLargeDecreaseImage hP hn
    obtain ⟨B, hB, hlt⟩ := h δ hδ
    exact hlt.not_ge (hlower B hB)

/-- The large-decrease criterion for all periodic aliquot inputs, allowing
each point its own positive return time. -/
theorem hasDensity_zero_periodicPts_iff_aliquotLargeDecreaseImage :
    (Function.periodicPts s).HasDensity 0 ↔ ∀ ε > (0 : ℝ), ∃ B : ℕ, 1 ≤ B ∧
      (aliquotLargeDecreaseImage (Function.periodicPts s) B).upperDensity < ε :=
  hasDensity_zero_iff_aliquotLargeDecreaseImage (Function.bijOn_periodicPts s)

end ErdosSwarm.Erdos955
