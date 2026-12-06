import ErdosSwarm

/-! Root-import checks for total interval length and density-zero aliquot preimages. -/

namespace CheckTotalRadius

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

example {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ C : Finset (ℝ × ℝ), C.card ≤ K → (∀ I ∈ C, 0 ≤ I.2) →
      (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
        ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
        (2 / a) * (∑ I ∈ C, I.2) + ε * X :=
  eventually_card_aliquot_output_intervals_le ha K hε

-- The cardinality bound may depend on the prescribed radius budget.
example {A : Set ℕ} (hA : ∀ D : ℕ, 0 < D → ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
    ∀ᶠ X : ℕ in atTop, ∃ C : Finset (ℝ × ℝ), C.card ≤ K ∧ (∀ I ∈ C, 0 ≤ I.2) ∧
      (∑ I ∈ C, I.2) ≤ δ * X ∧ ∀ m ∈ A, (X : ℝ) / D < m → (m : ℝ) ≤ D * (X : ℝ) →
        ∃ I ∈ C, |(m : ℝ) - I.1| ≤ I.2) :
    A.HasDensity 0 ∧ (s ⁻¹' A).HasDensity 0 := by
  have h : HasSmallTotalRadiusCover A := by
    intro D hD δ hδ
    obtain ⟨K, hK⟩ := hA D hD δ hδ
    refine ⟨K, ?_⟩
    filter_upwards [hK] with X hX
    obtain ⟨C, hc, hw, htotal, hcover⟩ := hX
    refine ⟨C, hc, hw, htotal, fun m hm hlo hhi => hcover m hm ?_ (by exact_mod_cast hhi)⟩
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hD)).mpr
    exact_mod_cast (Nat.mul_comm D m ▸ hlo : X < m * D)
  exact ⟨h.hasDensity_zero, h.preimage_s⟩

example : (s ⁻¹' dyadicBlocks).HasDensity 0 :=
  hasShortIntervalCover_dyadicBlocks.hasSmallTotalRadiusCover.preimage_s

private theorem mem_bands (x : ℝ) :
    (∃ I ∈ ({(11 / 2, 3 / 2), (7, 1)} : Finset (ℝ × ℝ)), |x - I.1| ≤ I.2) ↔
      4 ≤ x ∧ x ≤ 8 := by
  simp only [exists_mem_insert, mem_singleton, exists_eq_left, abs_le]
  constructor
  · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> constructor <;> linarith
  · rintro ⟨_, _⟩
    rcases le_total x 6 with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith

-- All four endpoints of [4,7] ∪ [6,8] occur. Inputs 6, 8 and 25 land in
-- the overlap [6,7], each counted once. The cutoff aX=4 includes input 9.
example : (Ioc 0 25).filter (fun n => (4 / 25 : ℝ) * 25 ≤ s n ∧
    ∃ I ∈ ({(11 / 2, 3 / 2), (7, 1)} : Finset (ℝ × ℝ)), |(s n : ℝ) - I.1| ≤ I.2) =
      {6, 8, 9, 10, 25} := by
  calc
    _ = (Ioc 0 25).filter (fun n => 4 ≤ s n ∧ s n ≤ 8) := by
      ext n
      simp only [mem_filter, mem_bands, show (4 / 25 : ℝ) * 25 = 4 by norm_num, and_self_left]
      norm_cast
    _ = _ := by decide +kernel

-- At aX=6 a radius-zero interval retains both inputs with output exactly 6.
example : (Ioc 0 25).filter (fun n => (6 / 25 : ℝ) * 25 ≤ s n ∧
    ∃ I ∈ ({(6, 0)} : Finset (ℝ × ℝ)), |(s n : ℝ) - I.1| ≤ I.2) = {6, 25} := by
  calc
    _ = (Ioc 0 25).filter (fun n => s n = 6) := by
      ext n
      simp only [mem_filter, mem_singleton, exists_eq_left, abs_nonpos_iff, sub_eq_zero,
        show (6 / 25 : ℝ) * 25 = 6 by norm_num, and_congr_right_iff]
      intro _
      norm_cast
      exact ⟨And.right, fun h => ⟨h.ge, h⟩⟩
    _ = _ := by decide +kernel

example (X : ℕ) (a : ℝ) : (Ioc 0 X).filter (fun n => a * X ≤ (s n : ℝ) ∧
    ∃ I ∈ (∅ : Finset (ℝ × ℝ)), |(s n : ℝ) - I.1| ≤ I.2) = ∅ := by simp

#print axioms card_aliquot_output_intervals_le
#print axioms eventually_card_aliquot_output_intervals_le
#print axioms HasSmallTotalRadiusCover.hasDensity_zero
#print axioms HasSmallTotalRadiusCover.preimage_s
#print axioms HasShortIntervalCover.hasSmallTotalRadiusCover

end CheckTotalRadius
