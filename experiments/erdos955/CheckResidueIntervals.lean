import ErdosSwarm

/-! Root-import checks for residue-weighted interval covers in Erdős problem 955. -/

namespace CheckResidueIntervals

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

-- The logarithmic coefficient is uniform in the modulus. For a fixed modulus
-- the threshold works simultaneously for every family of bands and masks.
example {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ q : ℕ, 0 < q → ∃ N : ℕ, ∀ X ≥ N, ∀ C : Finset (ResidueInterval q),
      (∑ I ∈ C, (I.residues.card : ℝ) / q) ≤ c * Real.log X →
      (∀ I ∈ C, 0 ≤ I.radius) →
      (((Ioc 0 X).filter fun n => a * X ≤ (s n : ℝ) ∧ ∃ I ∈ C,
        |(s n : ℝ) - I.center| ≤ I.radius ∧ (s n : ZMod q) ∈ I.residues).card : ℝ) ≤
        (2 / a) * (∑ I ∈ C, (I.residues.card : ℝ) / q * I.radius) + ε * X := by
  obtain ⟨c, hc, hb⟩ := eventually_card_aliquot_residue_intervals_le ha hε
  refine ⟨c, hc, ?_⟩
  intro q hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb q hq)
  refine ⟨N, ?_⟩
  intro X hX C hC hw
  convert! hN X hX C hC hw using 1
  apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
  ext n
  rw [mem_filter, mem_filter]
  rfl

-- A single modulus works throughout the tail in X; the covers can move.
example {A : Set ℕ} (hA : ∀ D : ℕ, 0 < D → ∀ δ > (0 : ℝ), ∃ q : ℕ, 0 < q ∧
    ∃ N : ℕ, ∀ X ≥ N, ∃ C : Finset (ResidueInterval q),
      (∑ I ∈ C, (I.residues.card : ℝ) / q) ≤ δ * Real.log X ∧
      (∀ I ∈ C, 0 ≤ I.radius) ∧ (∑ I ∈ C, (I.residues.card : ℝ) / q * I.radius) ≤ δ * X ∧
      ∀ m ∈ A, (X : ℝ) / D < (m : ℝ) → m ≤ D * X →
        ∃ I ∈ C, |(m : ℝ) - I.center| ≤ I.radius ∧ (m : ZMod q) ∈ I.residues) :
    A.HasDensity 0 ∧ (s ⁻¹' A).HasDensity 0 := by
  have h : HasResidueIntervalCover A := by
    intro D hD δ hδ
    obtain ⟨q, hq, N, htail⟩ := hA D hD δ hδ
    refine ⟨q, hq, eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro X hX
    obtain ⟨C, hc, hw, hsum, hcover⟩ := htail X hX
    refine ⟨C, hc, hw, hsum, fun m hm hlo hhi => hcover m hm ?_ hhi⟩
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hD)).mpr
    exact_mod_cast hlo.trans_eq (Nat.mul_comm D m)
  exact ⟨h.hasDensity_zero, h.preimage_s⟩

example {A : Set ℕ} (h : HasSublogIntervalCover A) : HasResidueIntervalCover A :=
  h.hasResidueIntervalCover

private noncomputable def band {q : ℕ} (lo hi : ℕ) (R : Finset (ZMod q)) : ResidueInterval q :=
  ⟨((lo : ℝ) + hi) / 2, ((hi : ℝ) - lo) / 2, R⟩

private theorem matches_band {q lo hi n : ℕ} (R : Finset (ZMod q)) :
    (band lo hi R).Matches n ↔ (lo ≤ n ∧ n ≤ hi) ∧ (n : ZMod q) ∈ R := by
  simp only [ResidueInterval.Matches, band, abs_le, and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨hl, hh⟩
    exact ⟨by exact_mod_cast (by linarith only [hl] : (lo : ℝ) ≤ n),
      by exact_mod_cast (by linarith only [hh] : (n : ℝ) ≤ hi)⟩
  · rintro ⟨hl, hh⟩
    constructor
    · linarith only [Nat.cast_le (α := ℝ).mpr hl]
    · linarith only [Nat.cast_le (α := ℝ).mpr hh]

-- The zero-width full mask modulo one includes its endpoint; an empty
-- mask contributes zero weight and admits no integer, at any radius.
example (n : ℕ) : (band 6 6 (univ : Finset (ZMod 1))).Matches n ↔ n = 6 := by
  simp only [matches_band, mem_univ, and_true]
  omega

example {q lo hi n : ℕ} : ¬(band lo hi (∅ : Finset (ZMod q))).Matches n := by
  simp [matches_band]

example : (band 4 6 ({0, 1} : Finset (ZMod 3))).weight = 2 / 3 ∧
    (band 0 100 (∅ : Finset (ZMod 3))).weight = 0 ∧
    (band 6 6 (univ : Finset (ZMod 1))).weight = 1 := by
  have hc : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  simp [band, ResidueInterval.weight, hc]

-- Of the twelve input classes, eight meet the reflected mask {0,1} modulo 3.
example : (range 12).filter (fun n : ℕ => -(n : ZMod 3) ∈ ({0, 1} : Finset (ZMod 3))) =
    {0, 2, 3, 5, 6, 8, 9, 11} := by decide +kernel

private noncomputable def bands : Finset (ResidueInterval 3) :=
  {band 4 6 {0, 1}, band 6 8 {0, 2}, band 0 100 ∅}

-- At X=25 and aX=4, input 9 attains the cutoff. Inputs 6 and 25
-- match both bands at output 6. Output 7 is excluded by its residue.
example : (Ioc 0 25).filter (fun n => (4 / 25 : ℝ) * 25 ≤ s n ∧
    ∃ I ∈ bands, I.Matches (s n)) = {6, 9, 10, 25} := by
  calc
    _ = (Ioc 0 25).filter (fun n => 4 ≤ s n ∧
        (((4 ≤ s n ∧ s n ≤ 6) ∧ (s n : ZMod 3) ∈ ({0, 1} : Finset (ZMod 3))) ∨
        ((6 ≤ s n ∧ s n ≤ 8) ∧ (s n : ZMod 3) ∈ ({0, 2} : Finset (ZMod 3))))) := by
      ext n
      simp only [mem_filter, bands, exists_mem_insert, mem_singleton, exists_eq_left, matches_band,
        notMem_empty, and_false, or_false, show (4 / 25 : ℝ) * 25 = 4 by norm_num]
      norm_cast
    _ = _ := by decide +kernel

example : ¬ (30 < 2 * 15 ∧ 15 ≤ 2 * 30) ∧ (30 < 2 * 60 ∧ 60 ≤ 2 * 30) := by decide

#print axioms card_periodic_slope_window_le_on
#print axioms card_aliquot_output_intervals_le_on_periodic
#print axioms eventually_card_aliquot_residue_intervals_le
#print axioms card_residue_intervals_le
#print axioms HasResidueIntervalCover.hasDensity_zero
#print axioms HasResidueIntervalCover.preimage_s
#print axioms HasSublogIntervalCover.hasResidueIntervalCover

end CheckResidueIntervals
