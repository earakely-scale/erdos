import ErdosSwarm

/-! Root-import checks for aliquot preimages of targets with short interval covers. -/

namespace CheckShortIntervalCovers

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

-- State the criterion with real endpoints X/D and DX. Only the number
-- of centers is fixed before the relative radius and the cutoff.
example {A : Set ℕ} (hA : ∀ D : ℕ, 0 < D → ∃ K : ℕ, ∀ η : ℝ, 0 < η →
    ∀ᶠ X : ℕ in atTop, ∃ C : Finset ℝ, C.card ≤ K ∧ ∀ a ∈ A,
      (X : ℝ) / D < a → (a : ℝ) ≤ D * (X : ℝ) → ∃ t ∈ C, |(a : ℝ) - t| ≤ η * X) :
    (s ⁻¹' A).HasDensity 0 := by
  apply HasShortIntervalCover.preimage_s
  intro D hD
  obtain ⟨K, hK⟩ := hA D hD
  refine ⟨K, fun η hη => ?_⟩
  filter_upwards [hK η hη] with X hX
  obtain ⟨C, hcard, hC⟩ := hX
  refine ⟨C, hcard, fun a ha hlo hhi => hC a ha ?_ (by exact_mod_cast hhi)⟩
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hD)).mpr
  exact_mod_cast (Nat.mul_comm D a ▸ hlo : X < a * D)

-- The j=3 block is [8,10], and j=1 contributes [2,3].
example : 2 ∈ dyadicBlocks ∧ 3 ∈ dyadicBlocks ∧ 8 ∈ dyadicBlocks ∧ 10 ∈ dyadicBlocks := by
  exact ⟨⟨1, by decide, by decide, by decide⟩, ⟨1, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide⟩, ⟨3, by decide, by decide, by decide⟩⟩

example : 11 ∉ dyadicBlocks := by
  rintro ⟨j, hj, hl, hr⟩
  have hlog : j ≤ Nat.log 2 11 := Nat.le_log_of_pow_le (by decide) hl
  rw [show Nat.log 2 11 = 3 by decide] at hlog
  interval_cases j <;> norm_num at *

-- Check the application against the union of closed natural intervals.
private theorem blocks_eq :
    dyadicBlocks = ⋃ j : ℕ, ⋃ (_ : 1 ≤ j), Set.Icc (2 ^ j) (2 ^ j + 2 ^ j / (j + 1)) := by
  ext a
  simp [dyadicBlocks, and_left_comm]

example :
    (s ⁻¹' (⋃ j : ℕ, ⋃ (_ : 1 ≤ j), Set.Icc (2 ^ j) (2 ^ j + 2 ^ j / (j + 1)))).HasDensity 0 :=
  blocks_eq ▸ hasDensity_zero_preimage_dyadicBlocks

example : dyadicBlocks.HasDensity 0 ∧ upperBuckDensity dyadicBlocks = 1 :=
  ⟨hasDensity_zero_dyadicBlocks, upperBuckDensity_dyadicBlocks⟩

example (L : ℕ) : ∃ u : ℕ, Set.Ico u (u + L) ⊆ dyadicBlocks :=
  exists_Ico_subset_dyadicBlocks L

example {j : ℕ} (hj : 1 ≤ j) :
    (2 : ℝ) ^ j / (j + 1 : ℝ) ≤
      (((Ioc 0 (2 ^ j + 2 ^ j / (j + 1))).filter (· ∈ dyadicBlocks)).card : ℝ) :=
  le_card_dyadicBlocks_at_endpoint hj

#print axioms HasShortIntervalCover.preimage_s
#print axioms HasShortIntervalCover.hasDensity_zero
#print axioms hasShortIntervalCover_dyadicBlocks
#print axioms hasDensity_zero_dyadicBlocks
#print axioms hasDensity_zero_preimage_dyadicBlocks
#print axioms le_card_dyadicBlocks_at_endpoint
#print axioms exists_Ico_subset_dyadicBlocks
#print axioms upperBuckDensity_eq_one_of_long_intervals
#print axioms upperBuckDensity_dyadicBlocks

end CheckShortIntervalCovers
