import ErdosSwarm.Erdos5DifferenceCover

/-!
# Erdős #5: from the nine-point difference property to the measure bound

Banks, Freiberg and Maynard [BFM16, Theorem 1.1] prove that among any nine nonnegative reals
`β₁ ≤ ⋯ ≤ β₉` some difference `βⱼ - βᵢ` (`i < j`) is a limit point of the normalized prime gaps.
Their Corollary 1.2 deduces `λ([0,T] ∩ S) ≥ (1 - o(1)) T / 8`. This file proves that deduction
in Lean. The nine-point property itself is *not* proved here: it is a hypothesis, taken
verbatim from FC as `type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard`.

* `ofReal_sub_le_card_mul_volume`: if `A ⊆ [0, C]` has at most `k` points and every `x ≥ C`
  has some `x - a ∈ S` with `a ∈ A`, then `T - C ≤ k · λ(S ∩ [0, T])` (for `T < C` the left
  side is `ENNReal.ofReal` of a negative number, i.e. `0`, so no `C ≤ T` hypothesis is needed).
  The translates `a + (S ∩ [0,T])` cover `[C, T]`; use finite subadditivity and translation
  invariance of Lebesgue measure.
* `eventually_ofReal_le_volume`: the same hypotheses give `(1 - ε) T / k ≤ λ(S ∩ [0, T])`
  eventually, for every `ε > 0`.
* `exists_cover_of_nine`: the nine-point property for an arbitrary `S : Set ℝ` gives such an
  `A` with at most `8` points. Take a largest finite set of nonnegative reals with no
  difference in `S` (it has at most 8 points). Adding any `x ≥ max A` creates a difference
  `x - a ∈ S`; for `x ∈ A`, the constant family gives `0 ∈ S`. No closedness is needed.
* `banks_freiberg_maynard_measure_of_nine_point`: the FC nine-point statement implies the
  FC measure statement `erdos_5.variants.banks_freiberg_maynard_measure`.

Reference: W. D. Banks, T. Freiberg, J. Maynard, *On limit points of the sequence of normalized
prime gaps*, Proc. Lond. Math. Soc. (3) 113 (2016), 515–539 (as cited in pinned FC 5.lean).
The prime-gap input (the nine-point property) remains a hypothesis.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace ErdosSwarm.Erdos5

/-- Finite translates of `S ∩ [0, T]` by `A ⊆ [0, C]` cover `[C, T]`, so
`T - C ≤ k · λ(S ∩ [0, T])`. -/
theorem ofReal_sub_le_card_mul_volume (S : Set ℝ) (A : Finset ℝ) {C T : ℝ} {k : ℕ}
    (hA : ∀ a ∈ A, a ∈ Icc 0 C) (hk : A.card ≤ k)
    (hcov : ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S) :
    ENNReal.ofReal (T - C) ≤ (k : ℝ≥0∞) * volume (S ∩ Icc 0 T) := by
  have hsub : Icc C T ⊆ ⋃ a ∈ A, (fun x => x + -a) ⁻¹' (S ∩ Icc 0 T) := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hcov x hx.1
    have haC := hA a ha
    simp only [mem_iUnion, mem_preimage, mem_inter_iff, mem_Icc, ← sub_eq_add_neg]
    exact ⟨a, ha, hxa, by linarith [hx.1, haC.2], by linarith [hx.2, haC.1]⟩
  calc ENNReal.ofReal (T - C) = volume (Icc C T) := Real.volume_Icc.symm
    _ ≤ volume (⋃ a ∈ A, (fun x => x + -a) ⁻¹' (S ∩ Icc 0 T)) := measure_mono hsub
    _ ≤ ∑ a ∈ A, volume ((fun x => x + -a) ⁻¹' (S ∩ Icc 0 T)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _a ∈ A, volume (S ∩ Icc 0 T) :=
        Finset.sum_congr rfl fun a _ => measure_preimage_add_right volume (-a) _
    _ = (A.card : ℝ≥0∞) * volume (S ∩ Icc 0 T) := by simp
    _ ≤ (k : ℝ≥0∞) * volume (S ∩ Icc 0 T) := by gcongr

/-- The covering hypothesis gives `λ(S ∩ [0, T]) ≥ (1 - ε) T / k` for all large `T`. -/
theorem eventually_ofReal_le_volume (S : Set ℝ) (A : Finset ℝ) {C : ℝ} {k : ℕ} (hk0 : 0 < k)
    (hA : ∀ a ∈ A, a ∈ Icc 0 C) (hk : A.card ≤ k)
    (hcov : ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal ((1 - ε) * T / k) ≤ volume (S ∩ Icc 0 T) := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (C / ε)] with T hTε
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hCε : C ≤ ε * T := by rwa [div_le_iff₀' hε] at hTε
  have h1 : (1 - ε) * T / k ≤ (T - C) / k :=
    div_le_div_of_nonneg_right (by linarith) hkpos.le
  calc ENNReal.ofReal ((1 - ε) * T / k) ≤ ENNReal.ofReal ((T - C) / k) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (T - C) / (k : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos hkpos, ENNReal.ofReal_natCast]
    _ ≤ volume (S ∩ Icc 0 T) := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [mul_comm]
        exact ofReal_sub_le_card_mul_volume S A (T := T) hA hk hcov

/-- The nine-point property, for an arbitrary set `S`, in the form of FC's
`erdos_5.variants.banks_freiberg_maynard`. -/
def NinePoint (S : Set ℝ) : Prop :=
  ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → Monotone β → ∃ i j, i < j ∧ β j - β i ∈ S

theorem card_le_eight_of_spread {S : Set ℝ} (h9 : NinePoint S) {A : Finset ℝ}
    (hA : Spread S A) : A.card ≤ 8 :=
  card_le_of_spread (k := 8) h9 hA

theorem zero_mem_of_nine {S : Set ℝ} (h9 : NinePoint S) : (0 : ℝ) ∈ S :=
  zero_mem_of_finite_differences (k := 8) h9

/-- The nine-point property gives at most eight translates covering a half-line. -/
theorem exists_cover_of_nine {S : Set ℝ} (h9 : NinePoint S) :
    ∃ A : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ A.card ≤ 8 ∧ (∀ a ∈ A, a ∈ Icc 0 C) ∧
      ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S := by
  obtain ⟨A, C, hC, hA, hcard, hcov⟩ := exists_cover_of_finite_differences (k := 8) h9
  exact ⟨A, C, hC, hcard, hA, hcov⟩

/-- The general consequence: the nine-point property for `S` gives
`λ(S ∩ [0, T]) ≥ (1 - ε) T / 8` for all large `T`. -/
theorem eventually_volume_ge_of_nine {S : Set ℝ} (h9 : NinePoint S) :
    ∀ ε > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ENNReal.ofReal ((1 - ε) * T / 8) ≤ volume (S ∩ Icc 0 T) := by
  obtain ⟨A, C, -, hcard, hA, hcov⟩ := exists_cover_of_nine h9
  simpa using eventually_ofReal_le_volume S A (k := 8) (by norm_num) hA hcard hcov

/-- [BFM16, Corollary 1.2] from [BFM16, Theorem 1.1]: the FC nine-point statement implies the
FC measure statement. -/
theorem banks_freiberg_maynard_measure_of_nine_point
    (h : type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) :
    type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard_measure :=
  eventually_volume_ge_of_nine h

end ErdosSwarm.Erdos5
