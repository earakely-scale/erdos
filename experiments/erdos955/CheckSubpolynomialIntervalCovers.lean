import ErdosSwarm

/-! Root-import checks for the subpolynomial interval-cover case of Erdős #955. -/

namespace CheckSubpolynomialIntervalCovers

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

-- Each exponent and each radius budget has its own threshold. The family
-- may vary with X, and covers the strict lower and inclusive upper window.
example (A : Set ℕ) : HasSubpolynomialIntervalCover A ↔
    ∀ D : ℕ, 0 < D → ∀ κ : ℝ, 0 < κ → ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ X ≥ N, ∃ C : Finset (ℝ × ℝ), (C.card : ℝ) ≤ (X : ℝ) ^ κ ∧
        (∀ I ∈ C, 0 ≤ I.2) ∧ (∑ I ∈ C, I.2) ≤ δ * X ∧ ∀ m ∈ A,
          X < D * m → m ≤ D * X → ∃ I ∈ C, |(m : ℝ) - I.1| ≤ I.2 := by
  constructor
  · exact fun h D hD κ hκ δ hδ => eventually_atTop.mp (h D hD κ δ hκ hδ)
  · exact fun h D hD κ δ hκ hδ => eventually_atTop.mpr (h D hD κ hκ δ hδ)

example {A : Set ℕ} (hA : HasSubpolynomialIntervalCover A) :
    A.HasDensity 0 ∧ (s ⁻¹' A).HasDensity 0 :=
  ⟨hA.hasDensity_zero, hA.preimage_s⟩

example {A : Set ℕ} (hA : HasSublogIntervalCover A) : HasSubpolynomialIntervalCover A :=
  hA.hasSubpolynomialIntervalCover

example : HasSubpolynomialIntervalCover spacedBlockLayers :=
  hasSublogIntervalCover_spacedBlockLayers.hasSubpolynomialIntervalCover

example : (({15, 16, 59, 60, 61} : Finset ℕ).filter fun m => 30 < 2 * m ∧ m ≤ 2 * 30) =
    {16, 59, 60} := by decide

private noncomputable def bands : Finset (ℝ × ℝ) := {(15, 1), (18, 2), (10, 0)}

private theorem bands_data : bands.card = 3 ∧ (∑ I ∈ bands, I.2) = 3 ∧ ∀ I ∈ bands, 0 ≤ I.2 := by
  norm_num [bands, Prod.ext_iff]
  rintro a b (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> norm_num

private theorem mem_bands (x : ℝ) :
    (∃ I ∈ bands, |x - I.1| ≤ I.2) ↔ x = 10 ∨ 14 ≤ x ∧ x ≤ 20 := by
  simp only [bands, exists_mem_insert, mem_singleton, exists_eq_left, abs_le]
  constructor
  · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩)
    · right; constructor <;> linarith
    · right; constructor <;> linarith
    · left; linarith
  · rintro (rfl | ⟨_, _⟩)
    · norm_num
    · rcases le_total x 16 with h | h
      · left; constructor <;> linarith
      · right; left; constructor <;> linarith

example {X Y D : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) (hDY : 2 * D ≤ Y)
    (hlog : 1 ≤ Real.log Y) :
    (((Ioc 0 X).filter fun n => X < D * s n ∧
      ∃ I ∈ bands, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      Real.sqrt X + 8 * X * Real.log Y / Real.log X + (X : ℝ) / Y +
      (64 * D / Real.log Y) * 3 * (1 + Real.log X) + (51 / Real.sqrt Y) * X := by
  simpa only [bands_data.1, bands_data.2.1, Nat.cast_ofNat, show (17 : ℝ) * 3 = 51 by norm_num]
    using card_aliquot_output_intervals_le_sieve hY hYX hDY hlog bands bands_data.2.2

-- The singleton retains input 14. Inputs 12 and 26 land on the shared
-- endpoint 16. The last input, 34, lands on the right endpoint 20.
example : (Ioc 0 34).filter (fun n => 34 < 4 * s n ∧
    ∃ I ∈ bands, |(s n : ℝ) - I.1| ≤ I.2) = {12, 14, 16, 22, 26, 33, 34} := by
  calc
    _ = (Ioc 0 34).filter (fun n => 34 < 4 * s n ∧ (s n = 10 ∨ 14 ≤ s n ∧ s n ≤ 20)) := by
      ext n
      simp only [mem_filter, mem_bands]
      norm_cast
    _ = _ := by decide +kernel

-- On the cofactor-2 row, 7 maps to the singleton but equals the excluded
-- prime cutoff. The product 2 * 17 attains the inclusive input cutoff.
example : (Ioc 7 34).filter (fun p => p.Prime ∧ 2 * p ≤ 34 ∧
    ∃ I ∈ bands, |(s (2 * p) : ℝ) - I.1| ≤ I.2) = {11, 13, 17} := by
  calc
    _ = (Ioc 7 34).filter (fun p => p.Prime ∧ 2 * p ≤ 34 ∧
        (s (2 * p) = 10 ∨ 14 ≤ s (2 * p) ∧ s (2 * p) ≤ 20)) := by
      ext p
      simp only [mem_filter, mem_bands]
      norm_cast
    _ = _ := by decide +kernel

#print axioms card_aliquot_output_intervals_le_sieve
#print axioms eventually_card_aliquot_output_intervals_le_rpow
#print axioms HasSublogIntervalCover.hasSubpolynomialIntervalCover
#print axioms HasSubpolynomialIntervalCover.hasDensity_zero
#print axioms HasSubpolynomialIntervalCover.preimage_s

end CheckSubpolynomialIntervalCovers
