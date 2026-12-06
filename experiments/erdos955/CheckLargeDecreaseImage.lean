import ErdosSwarm

/-! Root-import checks for the large-decrease criterion on a bijective aliquot domain. -/

namespace CheckLargeDecreaseImage

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s s_six)

example {P : Set ℕ} (hP : Set.BijOn s P P) :
    P.HasDensity 0 ↔ ∀ ε > (0 : ℝ), ∃ B : ℕ, 1 ≤ B ∧
      (s '' {n ∈ P | B * s n < n}).upperDensity < ε :=
  hasDensity_zero_iff_aliquotLargeDecreaseImage hP

example : (Function.periodicPts s).HasDensity 0 ↔ ∀ ε > (0 : ℝ), ∃ B : ℕ, 1 ≤ B ∧
    (s '' {n ∈ Function.periodicPts s | B * s n < n}).upperDensity < ε :=
  hasDensity_zero_periodicPts_iff_aliquotLargeDecreaseImage

example {P : Set ℕ} (hP : Set.BijOn s P P) (hn : ¬ P.HasDensity 0) :
    ∃ δ > (0 : ℝ), ∀ B : ℕ, 1 ≤ B → δ ≤ (s '' {n ∈ P | B * s n < n}).upperDensity :=
  exists_pos_le_upperDensity_aliquotLargeDecreaseImage hP hn

private theorem s220 : s 220 = 284 := by decide +kernel
private theorem s284 : s 284 = 220 := by decide +kernel

-- The decrease from 284 contributes its endpoint 220 at threshold one.
example : aliquotLargeDecreaseImage {220, 284} 1 = {220} := by
  ext y
  simp [aliquotLargeDecreaseImage, and_assoc, s220, s284, eq_comm]

example : aliquotLargeDecreaseImage {220, 284} 2 = ∅ := by
  ext y
  norm_num [aliquotLargeDecreaseImage, and_assoc, s220, s284]

-- At the perfect number 6 the two sides of the threshold are equal.
example : aliquotLargeDecreaseImage {6} 1 = ∅ := by
  ext y
  simp [aliquotLargeDecreaseImage, and_assoc, s_six]

#print axioms aliquotLargeDecreaseImage
#print axioms hasDensity_zero_image_sdiff_aliquotLargeDecreaseImage
#print axioms exists_pos_le_upperDensity_aliquotLargeDecreaseImage
#print axioms hasDensity_zero_iff_aliquotLargeDecreaseImage
#print axioms hasDensity_zero_periodicPts_iff_aliquotLargeDecreaseImage

end CheckLargeDecreaseImage
