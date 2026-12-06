import ErdosSwarm

/-! Root-import checks for subpolynomial residue-masked covers in Erdős problem 955. -/

namespace CheckSubpolynomialResidueIntervals

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

-- The budgets precede the modulus. Only the scale threshold depends on it,
-- and every family meeting the budgets at that scale is admissible.
example {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q : ℕ, 0 < q → ∃ N : ℕ, ∀ X ≥ N,
      ∀ C : Finset (ResidueInterval q), (∑ I ∈ C, (I.residues.card : ℝ) / q) ≤ (X : ℝ) ^ κ →
        (∀ I ∈ C, 0 ≤ I.radius) → (∑ I ∈ C, (I.residues.card : ℝ) / q * I.radius) ≤ δ * X →
        (((Ioc 0 X).filter fun n => X < D * s n ∧ ∃ I ∈ C,
          |(s n : ℝ) - I.center| ≤ I.radius ∧ (s n : ZMod q) ∈ I.residues).card : ℝ) ≤ ε * X := by
  obtain ⟨κ, hκ, δ, hδ, hb⟩ := eventually_card_aliquot_residue_intervals_le_rpow hD hε
  refine ⟨κ, hκ, δ, hδ, ?_⟩
  intro q hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb q hq)
  refine ⟨N, ?_⟩
  intro X hX C hc hw hr
  convert! hN X hX C hc hw hr using 1
  apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
  ext n
  rw [mem_filter, mem_filter]
  rfl

-- A fixed positive modulus works for all sufficiently large X. The cover
-- may move with X. The inequalities spell out both window endpoints.
example (A : Set ℕ) : HasSubpolynomialResidueIntervalCover A ↔
    ∀ D : ℕ, 0 < D → ∀ κ δ : ℝ, 0 < κ → 0 < δ → ∃ q : ℕ, 0 < q ∧
      ∃ N : ℕ, ∀ X ≥ N, ∃ C : Finset (ResidueInterval q),
        (∑ I ∈ C, I.weight) ≤ (X : ℝ) ^ κ ∧ (∀ I ∈ C, 0 ≤ I.radius) ∧
        (∑ I ∈ C, I.weight * I.radius) ≤ δ * X ∧
        ∀ n ∈ A, X < D * n → n ≤ D * X → ∃ I ∈ C, I.Matches n := by
  constructor
  · intro h D hD κ δ hκ hδ
    obtain ⟨q, hq, hb⟩ := h D hD κ δ hκ hδ
    exact ⟨q, hq, eventually_atTop.mp hb⟩
  · intro h D hD κ δ hκ hδ
    obtain ⟨q, hq, hb⟩ := h D hD κ δ hκ hδ
    exact ⟨q, hq, eventually_atTop.mpr hb⟩

example {A : Set ℕ} (h : HasSubpolynomialResidueIntervalCover A) :
    A.HasDensity 0 ∧ (s ⁻¹' A).HasDensity 0 := ⟨h.hasDensity_zero, h.preimage_s⟩

example {A : Set ℕ} (h : HasSubpolynomialIntervalCover A) : HasSubpolynomialResidueIntervalCover A :=
  h.hasSubpolynomialResidueIntervalCover

example {A : Set ℕ} (h : HasResidueIntervalCover A) : HasSubpolynomialResidueIntervalCover A :=
  h.hasSubpolynomialResidueIntervalCover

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

-- The full mask has weight one, even for a zero-radius closed interval.
example (n : ℕ) : (band 8 8 (univ : Finset (ZMod 1))).weight = 1 ∧
    ((band 8 8 (univ : Finset (ZMod 1))).Matches n ↔ n = 8) := by
  simp only [matches_band, mem_univ, and_true]
  exact ⟨by simp [band, ResidueInterval.weight], by omega⟩

-- Both wide masks allow residue zero and share an endpoint at 12. The
-- zero-radius band at 8 overlaps the first band. All allowed classes are nonunits.
private noncomputable def bands : Finset (ResidueInterval 6) :=
  {band 6 12 {0, 2}, band 12 24 {0, 4}, band 8 8 {2}}

private def inBands (n : ℕ) : Prop :=
  ((6 ≤ n ∧ n ≤ 12) ∧ (n : ZMod 6) ∈ ({0, 2} : Finset (ZMod 6))) ∨
  ((12 ≤ n ∧ n ≤ 24) ∧ (n : ZMod 6) ∈ ({0, 4} : Finset (ZMod 6))) ∨
  ((8 ≤ n ∧ n ≤ 8) ∧ (n : ZMod 6) ∈ ({2} : Finset (ZMod 6)))

private instance (n : ℕ) : Decidable (inBands n) := by unfold inBands; infer_instance

private theorem mem_bands (n : ℕ) : (∃ I ∈ bands, I.Matches n) ↔ inBands n := by
  simp only [bands, exists_mem_insert, mem_singleton, exists_eq_left, matches_band, inBands]

-- Six matches the mask but is the excluded lower endpoint. Twenty-four
-- matches residue zero at the included upper endpoint. Twenty is inside
-- the second interval and fails its residue test.
example : (range 26).filter (fun n => 12 < 2 * n ∧ n ≤ 2 * 12 ∧ ∃ I ∈ bands, I.Matches n) =
    {8, 12, 16, 18, 22, 24} := by
  simp_rw [mem_bands]
  decide +kernel

-- For positive inputs through 24, the same masks admit outputs 8, 16 and 22
-- in the window (6,96]. The output 8 is counted once despite the overlap.
example : (Ioc 0 24).filter (fun n => 24 < 4 * s n ∧ s n ≤ 4 * 24 ∧ ∃ I ∈ bands, I.Matches (s n)) =
    {10, 12, 20} := by
  simp_rw [mem_bands]
  decide +kernel

example : (∑ I ∈ bands, I.weight) = 5 / 6 ∧ (∑ I ∈ bands, I.weight * I.radius) = 3 := by
  have ha : ({0, 2} : Finset (ZMod 6)).card = 2 := by decide
  have hb : ({0, 4} : Finset (ZMod 6)).card = 2 := by decide
  norm_num [bands, band, ResidueInterval.weight, ResidueInterval.mk.injEq, ha, hb]

-- The cofactors 4 and 8 both have gcd 4 with 12. For the same input
-- residue 8 they impose different prime classes modulo 3.
example : ((Ioc 12 36).filter fun p => p.Prime ∧ 4 * p ≡ 8 [MOD 12]) = {17, 23, 29} ∧
    ((Ioc 12 36).filter fun p => p.Prime ∧ 8 * p ≡ 8 [MOD 12]) = {13, 19, 31} := by decide +kernel

#print axioms sum_inv_gcd_class_le
#print axioms card_aliquot_residue_intervals_le_sieve
#print axioms eventually_card_aliquot_residue_intervals_le_rpow
#print axioms HasSubpolynomialResidueIntervalCover.hasDensity_zero
#print axioms HasSubpolynomialResidueIntervalCover.preimage_s
#print axioms HasSubpolynomialIntervalCover.hasSubpolynomialResidueIntervalCover
#print axioms HasResidueIntervalCover.hasSubpolynomialResidueIntervalCover

end CheckSubpolynomialResidueIntervals
