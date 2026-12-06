import ErdosSwarm

/-! Root-import checks for the thickened ternary Cantor layers in Erdős problem 955. -/

namespace CheckCantorLayers

open Finset Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

-- Leading zeros are part of the construction. At j = 2 the strings are 00, 02, 20, 22.
example : ternaryCantorDigits 0 = {0} ∧ ternaryCantorDigits 2 = {0, 2, 6, 8} := by decide +kernel

-- Layer 1 contains exactly [9,12) and [15,18).
private theorem first_scale {n : ℕ} (hl : 9 ≤ n) (hr : n < 81) :
    n ∈ ternaryCantorLayers ↔ n ∈ ({9, 10, 11, 15, 16, 17} : Finset ℕ) := by
  rw [mem_ternaryCantorLayers_iff (j := 1) (by decide) hl hr]
  rw [show ternaryCantorLayer 1 = {9, 10, 11, 15, 16, 17} by decide +kernel]

example : 9 ∈ ternaryCantorLayers ∧ 11 ∈ ternaryCantorLayers ∧ 12 ∉ ternaryCantorLayers ∧
    14 ∉ ternaryCantorLayers ∧ 15 ∈ ternaryCantorLayers ∧ 17 ∈ ternaryCantorLayers ∧
    18 ∉ ternaryCantorLayers := by
  simp (disch := decide) only [first_scale]
  decide +kernel

-- The interval for prefix 2 in layer 2 is centered at 297/2 with radius 27/2.
-- It contains both blocks [135,144) and [153,162).
example : ternaryCantorPrefixInterval 2 1 2 = (297 / 2, 27 / 2) := by
  norm_num [ternaryCantorPrefixInterval]

example : 135 ∈ ternaryCantorLayer 2 ∧ 144 ∉ ternaryCantorLayer 2 ∧
    152 ∉ ternaryCantorLayer 2 ∧ 153 ∈ ternaryCantorLayer 2 ∧
    161 ∈ ternaryCantorLayer 2 ∧ 162 ∉ ternaryCantorLayer 2 := by decide +kernel

-- Check the density conclusion on the actual union of half-open blocks.
private theorem layers_eq :
    ternaryCantorLayers = ⋃ j : ℕ, ⋃ (_ : 1 ≤ j), ⋃ z ∈ ternaryCantorDigits j,
      Set.Ico (9 ^ j + 3 ^ j * z) (9 ^ j + 3 ^ j * z + 3 ^ j) := by
  ext n
  simp [ternaryCantorLayers, mem_ternaryCantorLayer, Nat.succ_le_iff, and_left_comm]

example : (s ⁻¹' (⋃ j : ℕ, ⋃ (_ : 1 ≤ j), ⋃ z ∈ ternaryCantorDigits j,
    Set.Ico (9 ^ j + 3 ^ j * z) (9 ^ j + 3 ^ j * z + 3 ^ j))).HasDensity 0 :=
  layers_eq ▸ hasDensity_zero_preimage_ternaryCantorLayers

example : 16 ∈ s ⁻¹' ternaryCantorLayers ∧ 22 ∉ s ⁻¹' ternaryCantorLayers := by
  change s 16 ∈ ternaryCantorLayers ∧ s 22 ∉ ternaryCantorLayers
  rw [show s 16 = 15 by decide +kernel, show s 22 = 14 by decide +kernel,
    first_scale (by decide) (by decide), first_scale (by decide) (by decide)]
  decide +kernel

example : HasSmallTotalRadiusCover ternaryCantorLayers ∧ ternaryCantorLayers.HasDensity 0 ∧
    upperBuckDensity ternaryCantorLayers = 1 :=
  ⟨hasSmallTotalRadiusCover_ternaryCantorLayers, hasDensity_zero_ternaryCantorLayers,
    upperBuckDensity_ternaryCantorLayers⟩

example {j : ℕ} (hj : 1 ≤ j) :
    6 ^ j ≤ ((Ioc 0 (2 * 9 ^ j - 1)).filter (· ∈ ternaryCantorLayers)).card :=
  le_card_ternaryCantorLayers_at_endpoint hj

-- At X = 81, even three closed intervals of radius 9/2 miss some point.
example (T : Finset ℝ) (hT : T.card ≤ 3) :
    ∃ a ∈ ternaryCantorLayers, 81 < 2 * a ∧ a ≤ 162 ∧ ∀ t ∈ T, 9 / 2 < |(a : ℝ) - t| := by
  have h := exists_far_ternaryCantorLayers_at_pow (j := 2) (m := 2) (by decide) (by decide) T
    (show T.card < 2 ^ 2 by omega)
  norm_num at h ⊢
  exact h

example (K : ℕ) : ∃ η > (0 : ℝ), ∀ N : ℕ, ∃ X ≥ N, ∀ T : Finset ℝ, T.card ≤ K →
    ∃ a ∈ ternaryCantorLayers, X < 2 * a ∧ a ≤ 2 * X ∧ ∀ t ∈ T, η * X < |(a : ℝ) - t| := by
  obtain ⟨η, hη, h⟩ := frequently_ternaryCantorLayers_misses_short_cover K
  exact ⟨η, hη, frequently_atTop.mp h⟩

#print axioms card_ternaryCantorLayer
#print axioms le_card_ternaryCantorLayers_at_endpoint
#print axioms upperBuckDensity_ternaryCantorLayers
#print axioms exists_ternaryCantorLayer_prefix_interval
#print axioms hasSmallTotalRadiusCover_ternaryCantorLayers
#print axioms hasDensity_zero_ternaryCantorLayers
#print axioms hasDensity_zero_preimage_ternaryCantorLayers
#print axioms exists_far_ternaryCantorLayers_at_pow
#print axioms frequently_ternaryCantorLayers_misses_short_cover
#print axioms not_hasShortIntervalCover_ternaryCantorLayers

end CheckCantorLayers
