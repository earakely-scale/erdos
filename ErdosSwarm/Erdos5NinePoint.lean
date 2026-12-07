import FormalConjectures.ErdosProblems.«5»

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

/-- A finite set of nonnegative reals none of whose differences lies in `S`. -/
def Spread (S : Set ℝ) (A : Finset ℝ) : Prop :=
  (∀ a ∈ A, 0 ≤ a) ∧ ∀ a ∈ A, ∀ b ∈ A, a < b → b - a ∉ S

theorem card_le_eight_of_spread {S : Set ℝ} (h9 : NinePoint S) {A : Finset ℝ}
    (hA : Spread S A) : A.card ≤ 8 := by
  by_contra hlt
  push Not at hlt
  let e := A.orderEmbOfFin rfl
  let β : Fin 9 → ℝ := fun i => e (Fin.castLE hlt i)
  have hβmem : ∀ i, β i ∈ A := fun i => A.orderEmbOfFin_mem rfl _
  have hβmono : StrictMono β := fun i j hij => e.strictMono (by simpa using hij)
  obtain ⟨i, j, hij, hS⟩ := h9 β (fun i => hA.1 _ (hβmem i)) hβmono.monotone
  exact hA.2 _ (hβmem i) _ (hβmem j) (hβmono hij) hS

theorem zero_mem_of_nine {S : Set ℝ} (h9 : NinePoint S) : (0 : ℝ) ∈ S := by
  obtain ⟨i, j, -, h⟩ := h9 (fun _ => 0) (fun _ => le_rfl) monotone_const
  simpa using h

/-- The nine-point property gives at most eight translates covering a half-line. -/
theorem exists_cover_of_nine {S : Set ℝ} (h9 : NinePoint S) :
    ∃ A : Finset ℝ, ∃ C : ℝ, 0 ≤ C ∧ A.card ≤ 8 ∧ (∀ a ∈ A, a ∈ Icc 0 C) ∧
      ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S := by
  classical
  let P : ℕ → Prop := fun n => ∃ A : Finset ℝ, Spread S A ∧ A.card = n
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨A, hA, hAcard⟩ : P (Nat.findGreatest P 8) := Nat.findGreatest_spec (Nat.zero_le 8) hP0
  have hmax : ∀ x, 0 ≤ x → x ∉ A → ¬ Spread S (insert x A) := by
    intro x hx hxA hins
    have hle : (insert x A).card ≤ 8 := card_le_eight_of_spread h9 hins
    rw [Finset.card_insert_of_notMem hxA] at hle
    refine Nat.findGreatest_is_greatest (P := P) (k := A.card + 1) ?_ hle
      ⟨insert x A, hins, Finset.card_insert_of_notMem hxA⟩
    omega
  set C : ℝ := (insert 0 A).max' (Finset.insert_nonempty _ _) with hCdef
  have hC0 : 0 ≤ C := (insert 0 A).le_max' 0 (Finset.mem_insert_self _ _)
  have haC : ∀ a ∈ A, a ≤ C := fun a ha => (insert 0 A).le_max' a (Finset.mem_insert_of_mem ha)
  refine ⟨A, C, hC0, card_le_eight_of_spread h9 hA, fun a ha => ⟨hA.1 a ha, haC a ha⟩, ?_⟩
  intro x hx
  by_cases hxA : x ∈ A
  · exact ⟨x, hxA, by simpa using zero_mem_of_nine h9⟩
  have hns := hmax x (hC0.trans hx) hxA
  by_contra hno
  push Not at hno
  apply hns
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hC0.trans hx
    · exact hA.1 a ha
  · intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact absurd hab (lt_irrefl _)
    · exact absurd ((haC b hb').trans hx) (not_le.2 hab)
    · exact hno a ha'
    · exact hA.2 a ha' b hb' hab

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
