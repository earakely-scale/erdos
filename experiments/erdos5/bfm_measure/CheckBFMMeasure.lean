import ErdosSwarm

/-! # Checking the nine-point ⇒ measure deduction for Erdős Problem 5 ([BFM16, Cor. 1.2]) -/

open MeasureTheory Filter Set
open scoped ENNReal

/-- The general finite translate estimate. -/
example (S : Set ℝ) (A : Finset ℝ) {C T : ℝ} {k : ℕ}
    (hA : ∀ a ∈ A, a ∈ Icc 0 C) (hk : A.card ≤ k)
    (hcov : ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S) :
    ENNReal.ofReal (T - C) ≤ (k : ℝ≥0∞) * volume (S ∩ Icc 0 T) :=
  ErdosSwarm.Erdos5.ofReal_sub_le_card_mul_volume S A hA hk hcov

/-- Its eventual `(1 - ε) T / k` form. -/
example (S : Set ℝ) (A : Finset ℝ) {C : ℝ} {k : ℕ} (hk0 : 0 < k)
    (hA : ∀ a ∈ A, a ∈ Icc 0 C) (hk : A.card ≤ k)
    (hcov : ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal ((1 - ε) * T / k) ≤ volume (S ∩ Icc 0 T) :=
  ErdosSwarm.Erdos5.eventually_ofReal_le_volume S A hk0 hA hk hcov

/-- The FC nine-point statement implies the FC measure statement. -/
example (h : type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) :
    type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard_measure :=
  ErdosSwarm.Erdos5.banks_freiberg_maynard_measure_of_nine_point h

/-- The same implication with both FC statements written out. -/
example (h : ∀ (β : Fin 9 → ℝ), (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ _root_.Erdos5.limitPointSet) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal ((1 - ε) * T / 8) ≤ volume (_root_.Erdos5.limitPointSet ∩ Icc 0 T) :=
  ErdosSwarm.Erdos5.banks_freiberg_maynard_measure_of_nine_point h

/-- An actual covering: `k = 1`, `A = {0}`, `S = [0, ∞)`, `C = 0`, at `T = 3`. -/
example : ENNReal.ofReal (3 - 0) ≤ ((1 : ℕ) : ℝ≥0∞) * volume (Ici (0 : ℝ) ∩ Icc 0 3) :=
  ErdosSwarm.Erdos5.ofReal_sub_le_card_mul_volume (Ici 0) {0} (C := 0)
    (by simp) (by simp) (fun x hx => ⟨0, by simp, by simpa using hx⟩)

/-- The covering there is tight: both sides equal `3`. -/
example : volume (Ici (0 : ℝ) ∩ Icc 0 3) = ENNReal.ofReal 3 := by
  rw [inter_eq_right.2 Icc_subset_Ici_self, Real.volume_Icc]; norm_num

/-- The covering produced from a nine-point set uses at most eight translates. -/
example {S : Set ℝ} (h9 : ErdosSwarm.Erdos5.NinePoint S) :
    ∃ A : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ A.card ≤ 8 ∧ (∀ a ∈ A, a ∈ Icc 0 C) ∧
      ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S :=
  ErdosSwarm.Erdos5.exists_cover_of_nine h9

/-- `NinePoint` is exactly the FC hypothesis applied to `limitPointSet`. -/
example : ErdosSwarm.Erdos5.NinePoint _root_.Erdos5.limitPointSet ↔
    type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard := Iff.rfl

#print axioms ErdosSwarm.Erdos5.ofReal_sub_le_card_mul_volume
#print axioms ErdosSwarm.Erdos5.eventually_ofReal_le_volume
#print axioms ErdosSwarm.Erdos5.exists_cover_of_nine
#print axioms ErdosSwarm.Erdos5.banks_freiberg_maynard_measure_of_nine_point
