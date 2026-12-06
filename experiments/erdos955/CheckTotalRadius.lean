import ErdosSwarm

/-! Root-import checks for total interval length and density-zero aliquot preimages. -/

namespace CheckTotalRadius

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

-- The least period through 6 has 60 residue classes, compared to 720 for 6!.
example : Nat.lcmUpto 6 = 60 ∧ 60 < Nat.factorial 6 := by decide +kernel

example (X : ℕ) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (C : Finset (ℝ × ℝ))
    (hw : ∀ I ∈ C, 0 ≤ I.2) :
    (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      X / (6 * η) + (2 / a) * (∑ I ∈ C, I.2) + C.card * (η * X / a + 60) := by
  have hdvd (d : ℕ) (hd : 0 < d) (hle : d ≤ 6) : d ∣ 60 := by
    interval_cases d <;> decide
  simpa only [Nat.cast_ofNat] using card_aliquot_output_intervals_le_of_common_multiple
    X (by decide : 0 < 60) (by decide : 0 < 6) hdvd ha hη C hw

example (X : ℕ) {Y : ℕ} (hY : 0 < Y) {a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (C : Finset (ℝ × ℝ)) (hw : ∀ I ∈ C, 0 ≤ I.2) :
    (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
      ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      X / ((Y : ℝ) * η) + (2 / a) * (∑ I ∈ C, I.2) +
        C.card * (η * X / a + Y.factorial) :=
  card_aliquot_output_intervals_le X hY ha hη C hw

-- Both constants are chosen before the entire interval family.
example {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ X ≥ N, ∀ C : Finset (ℝ × ℝ),
      (C.card : ℝ) ≤ c * Real.log X → (∀ I ∈ C, 0 ≤ I.2) →
      (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧
        ∃ I ∈ C, |(s n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
        (2 / a) * (∑ I ∈ C, I.2) + ε * X := by
  obtain ⟨c, hc, hbound⟩ := eventually_card_aliquot_output_intervals_le_log ha hε
  exact ⟨c, hc, eventually_atTop.mp hbound⟩

example {A : Set ℕ} (hA : ∀ D : ℕ, 0 < D → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℕ in atTop, ∃ C : Finset (ℝ × ℝ), (C.card : ℝ) ≤ δ * Real.log X ∧
      (∀ I ∈ C, 0 ≤ I.2) ∧ (∑ I ∈ C, I.2) ≤ δ * X ∧
      ∀ m ∈ A, X < D * m → m ≤ D * X → ∃ I ∈ C, |(m : ℝ) - I.1| ≤ I.2) :
    A.HasDensity 0 ∧ (s ⁻¹' A).HasDensity 0 := by
  have h : HasSublogIntervalCover A := hA
  exact ⟨h.hasDensity_zero, h.preimage_s⟩

example {A : Set ℕ} (hA : HasSmallTotalRadiusCover A) : HasSublogIntervalCover A :=
  hA.hasSublogIntervalCover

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

#print axioms card_aliquot_output_intervals_le_of_common_multiple
#print axioms card_aliquot_output_intervals_le_log
#print axioms eventually_card_aliquot_output_intervals_le_log
#print axioms HasSublogIntervalCover.hasDensity_zero
#print axioms HasSublogIntervalCover.preimage_s
#print axioms HasSmallTotalRadiusCover.hasSublogIntervalCover
#print axioms card_aliquot_output_intervals_le
#print axioms eventually_card_aliquot_output_intervals_le
#print axioms HasSmallTotalRadiusCover.hasDensity_zero
#print axioms HasSmallTotalRadiusCover.preimage_s
#print axioms HasShortIntervalCover.hasSmallTotalRadiusCover

end CheckTotalRadius
