import ErdosSwarm

/-! Root-import checks for the spaced blocks in Erdős problem 955. -/

namespace CheckSpacedBlockLayers

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

private theorem layers_eq : spacedBlockLayers =
    ⋃ j : ℕ, ⋃ (_ : 1 ≤ j), ⋃ i ∈ range j,
      Set.Ico (j * 2 ^ (j ^ 2) + i * 2 ^ (j ^ 2))
        (j * 2 ^ (j ^ 2) + i * 2 ^ (j ^ 2) + 2 ^ (j ^ 2) / j) := by
  ext n
  simp [spacedBlockLayers, mem_spacedBlockLayer, spacedBlockStart, spacedBlockBase,
    spacedBlockStep, spacedBlockLength, Nat.succ_le_iff, and_left_comm]

-- Layer 2 has spacing 16 and block length 8. Check the gap in the full set.
example : spacedBlockLayer 2 = Ico 32 40 ∪ Ico 48 56 := by decide +kernel

private theorem second_scale {n : ℕ} (hl : 32 ≤ n) (hr : n < 1536) :
    n ∈ spacedBlockLayers ↔ n ∈ spacedBlockLayer 2 :=
  mem_spacedBlockLayers_iff (by decide) hl hr

example : 32 ∈ spacedBlockLayers ∧ 39 ∈ spacedBlockLayers ∧ 40 ∉ spacedBlockLayers ∧
    47 ∉ spacedBlockLayers ∧ 48 ∈ spacedBlockLayers ∧ 55 ∈ spacedBlockLayers ∧
    56 ∉ spacedBlockLayers := by
  simp (disch := decide) only [second_scale]
  decide +kernel

-- For D = 2, the inclusive upper end at X = 16 admits 32, while the
-- strict lower end at X = 64 excludes 32 and admits 33.
example : ((spacedBlockLayer 2).filter fun n => 16 < 2 * n ∧ n ≤ 2 * 16) = {32} ∧
    32 ∉ ((spacedBlockLayer 2).filter fun n => 64 < 2 * n ∧ n ≤ 2 * 64) ∧
    33 ∈ ((spacedBlockLayer 2).filter fun n => 64 < 2 * n ∧ n ≤ 2 * 64) := by decide +kernel

example (D : ℕ) (hD : 1 ≤ D) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    ∃ C : Finset (ℝ × ℝ), (C.card : ℝ) ≤ δ * Real.log X ∧ (∀ I ∈ C, 0 ≤ I.2) ∧
      (∑ I ∈ C, I.2) ≤ δ * X ∧ ∀ n ∈ spacedBlockLayers, X < D * n → n ≤ D * X →
        ∃ I ∈ C, |(n : ℝ) - I.1| ≤ I.2 :=
  hasSublogIntervalCover_spacedBlockLayers D hD δ hδ

example : spacedBlockLayers.HasDensity 0 ∧ (s ⁻¹' spacedBlockLayers).HasDensity 0 ∧
    upperBuckDensity spacedBlockLayers = 1 ∧ ¬ HasSmallTotalRadiusCover spacedBlockLayers :=
  ⟨hasDensity_zero_spacedBlockLayers, hasDensity_zero_preimage_spacedBlockLayers,
    upperBuckDensity_spacedBlockLayers, not_hasSmallTotalRadiusCover_spacedBlockLayers⟩

example : (s ⁻¹' (⋃ j : ℕ, ⋃ (_ : 1 ≤ j), ⋃ i ∈ range j,
    Set.Ico (j * 2 ^ (j ^ 2) + i * 2 ^ (j ^ 2))
      (j * 2 ^ (j ^ 2) + i * 2 ^ (j ^ 2) + 2 ^ (j ^ 2) / j))).HasDensity 0 :=
  layers_eq ▸ hasDensity_zero_preimage_spacedBlockLayers

example (K N : ℕ) : ∃ j : ℕ, 0 < j ∧ N ≤ spacedBlockBase j ∧
    ∀ C : Finset (ℝ × ℝ), C.card ≤ K → (∀ I ∈ C, 0 ≤ I.2) →
      (∑ I ∈ C, I.2) ≤ (1 / 8 : ℝ) * spacedBlockBase j →
      ∃ n ∈ spacedBlockLayers, spacedBlockBase j < 2 * n ∧ n ≤ 2 * spacedBlockBase j ∧
        ∀ I ∈ C, I.2 < |(n : ℝ) - I.1| := by
  obtain ⟨X, hN, j, hj, rfl, hmiss⟩ :=
    frequently_atTop.mp (frequently_spacedBlockLayers_misses_totalRadiusCover K) N
  exact ⟨j, hj, hN, hmiss⟩

-- At j = 4, a closed interval of radius B₄/8 hits the first two starts at
-- its endpoints. A point interval hits the third. This attains K + j/4 = 3.
private noncomputable def intervals : Finset (ℝ × ℝ) := {(294912, 32768), (393216, 0)}

example : intervals.card = 2 ∧ (∀ I ∈ intervals, 0 ≤ I.2) ∧
    (∑ I ∈ intervals, I.2) = (spacedBlockBase 4 : ℝ) / 8 := by
  norm_num [intervals, spacedBlockBase, spacedBlockStep, Prod.ext_iff]
  rintro a b (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> norm_num

example : ((range 4).filter fun i =>
    ∃ I ∈ intervals, |(spacedBlockStart 4 i : ℝ) - I.1| ≤ I.2) = {0, 1, 2} := by
  rw [show range 4 = {0, 1, 2, 3} by decide]
  norm_num [filter_insert, filter_singleton, intervals, spacedBlockStart, spacedBlockBase, spacedBlockStep]

#print axioms hasSublogIntervalCover_spacedBlockLayers
#print axioms hasDensity_zero_spacedBlockLayers
#print axioms hasDensity_zero_preimage_spacedBlockLayers
#print axioms upperBuckDensity_spacedBlockLayers
#print axioms card_spacedBlockStarts_hit_le
#print axioms exists_missed_spacedBlockStart
#print axioms frequently_spacedBlockLayers_misses_totalRadiusCover
#print axioms not_hasSmallTotalRadiusCover_spacedBlockLayers

end CheckSpacedBlockLayers
