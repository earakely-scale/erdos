import ErdosSwarm.Erdos955PrimeCofactor
import ErdosSwarm.Erdos955SmoothNumbers

/-!
# Aliquot preimages of subpolynomial targets

If the number of elements of `A` below `t` is eventually at most `t ^ e` for every
positive real `e`, its aliquot preimage has natural density zero. This proves the
subpolynomial case of the Pollack–Pomerance–Thompson bound in Formal Conjectures,
Erdős problem 955. Their full bound permits target growth of order `t ^ (1/2 + o(1))`.

For outputs in `(1, C * X]`, split at the prime cutoff `Y = ⌊X ^ δ⌋`. Count smooth
inputs and inputs divisible by a large prime square directly. On the remaining inputs,
the cofactor and the output determine the large prime. After division by `X`, the
smooth estimate costs at most `8 * δ` in the limit, and the other contributions vanish.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)
open scoped Classical Topology

private theorem truncatedInputs_subset (A : Set ℕ) (X T Y : ℕ) :
    (range X).filter (fun n => 1 < s n ∧ s n < T ∧ s n ∈ A) ⊆
      Nat.smoothNumbersUpTo X (Y + 1) ∪ largePrimeSquareInputs X Y ∪
        primeCofactorInputs X Y ((range T).filter (· ∈ A)) := by
  intro n hn
  obtain ⟨hnX, hs, hT, hA⟩ := mem_filter.mp hn
  have hnpos : 0 < n := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, _root_.Erdos955.s] at hs
  have hnI := mem_Ioc.mpr ⟨hnpos, (mem_range.mp hnX).le⟩
  by_cases hsmooth : n ∈ Nat.smoothNumbers (Y + 1)
  · exact mem_union_left _ (mem_union_left _ (Nat.mem_smoothNumbersUpTo.mpr
      ⟨(mem_range.mp hnX).le, hsmooth⟩))
  rw [Nat.mem_smoothNumbers'] at hsmooth
  push Not at hsmooth
  obtain ⟨p, hp, ⟨m, rfl⟩, hYp⟩ := hsmooth
  by_cases hpm : p ∣ m
  · refine mem_union_left _ (mem_union_right _ (mem_largePrimeSquareInputs.mpr
      ⟨hnI, p, hp, hYp, ?_⟩))
    simpa [pow_two] using Nat.mul_dvd_mul_left p hpm
  · have hm : 1 < m := by
      by_contra! hm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
      · simp at hnpos
      · simp [s_prime hp] at hs
    exact mem_union_right _ (mem_primeCofactorInputs.mpr
      ⟨hnI, mem_filter.mpr ⟨mem_range.mpr hT, hA⟩, m, p, mul_comm _ _, hm, hp, hYp, hpm⟩)

/-- Bound the proportion of inputs below `X` with aliquot sum in `A ∩ (1,T)`.
The last term counts the possible targets below the strict cutoff `T`. -/
theorem truncated_preimage_div_le (A : Set ℕ) (T : ℕ) {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    (((range X).filter (fun n => 1 < s n ∧ s n < T ∧ s n ∈ A)).card : ℝ) / X ≤
      (Real.sqrt X)⁻¹ + 8 * (Real.log Y / Real.log X) + (Y : ℝ)⁻¹ +
        (Nat.count (· ∈ A) T : ℝ) / ((Y : ℝ) + 1) := by
  let B := (range T).filter (· ∈ A)
  have hcover := (card_le_card (truncatedInputs_subset A X T Y)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hcofactor : ((primeCofactorInputs X Y B).card : ℝ) ≤
      (X : ℝ) / ((Y : ℝ) + 1) * Nat.count (· ∈ A) T := by
    rw [Nat.count_eq_card_filter_range]
    calc
      _ ≤ (↑(X / (Y + 1)) : ℝ) * B.card := by exact_mod_cast card_primeCofactorInputs_le X Y B
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Nat.cast_add_one] using (Nat.cast_div_le (α := ℝ) (m := X) (n := Y + 1)))
        (Nat.cast_nonneg B.card)
  have hX : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  calc
    _ ≤ (((Nat.smoothNumbersUpTo X (Y + 1)).card : ℝ) + (largePrimeSquareInputs X Y).card +
        (primeCofactorInputs X Y B).card) / X :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcover) hX.le
    _ ≤ (Real.sqrt X + 8 * X * Real.log Y / Real.log X + (X : ℝ) / Y +
        (X : ℝ) / ((Y : ℝ) + 1) * Nat.count (· ∈ A) T) / X :=
      div_le_div_of_nonneg_right (add_le_add
        (add_le_add (card_smoothNumbersUpTo_le_sqrt_add_log hY hYX)
          (card_largePrimeSquareInputs_le (by omega) hYX)) hcofactor) hX.le
    _ = _ := by
      rw [← Real.sqrt_div_self]
      field_simp

/-- Enlarging a fixed linear cutoff to `X²` absorbs its constant into the exponent. -/
private theorem eventually_count_linear_le_rpow {A : Set ℕ}
    (hA : ∀ e : ℝ, 0 < e → ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ e)
    (C : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, (Nat.count (· ∈ A) (C * X + 1) : ℝ) ≤ (X : ℝ) ^ e := by
  have hsq : Tendsto (fun X : ℕ => X ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hsq.eventually (hA (e / 2) (by positivity)), eventually_gt_atTop C] with X h hX
  have hT : C * X + 1 ≤ X ^ 2 := by
    simpa only [pow_two] using
      Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right hX (by omega : 0 < X))
  calc
    _ ≤ (Nat.count (· ∈ A) (X ^ 2) : ℝ) := Nat.cast_le.mpr (Nat.count_monotone _ hT)
    _ ≤ (↑(X ^ 2) : ℝ) ^ (e / 2) := h
    _ = _ := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg X)]
      congr 1
      push_cast
      ring

/-- Every target with an eventually subpolynomial counting function has an aliquot
preimage of natural density zero. -/
theorem preimage_hasDensity_zero_of_subpolynomial {A : Set ℕ}
    (hA : ∀ e : ℝ, 0 < e → ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ e) :
    {n : ℕ | s n ∈ A}.HasDensity 0 := by
  apply preimage_hasDensity_zero_of_truncated_counts
  intro C _
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  let δ := min 1 (ε / 16)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : 8 * δ ≤ ε / 2 := by linarith [show δ ≤ ε / 16 from min_le_right _ _]
  let Y (X : ℕ) := ⌊(X : ℝ) ^ δ⌋₊
  have hY : Tendsto Y atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
  -- After division by X, only the smooth-number term can have positive limiting size.
  have hsqrt : Tendsto (fun X : ℕ => (Real.sqrt X)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hinv : Tendsto (fun X : ℕ => (Y X : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hY).inv_tendsto_atTop
  have hpow : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).comp tendsto_natCast_atTop_atTop
  have herr := ((hsqrt.add hinv).add hpow).eventually_lt_const
    (show 0 + 0 + 0 < ε / 2 by linarith)
  filter_upwards [herr, hY.eventually_ge_atTop 2, eventually_gt_atTop (1 : ℕ),
    eventually_count_linear_le_rpow hA C (by positivity : 0 < δ / 2)] with X hsmall hY₂ hX₁ hcount
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX₁
  have hy : 0 < (Y X : ℝ) := by exact_mod_cast (show 0 < Y X by omega)
  have hYX : Y X ≤ X := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hx.le hδ₁)
  have hlog : Real.log (Y X) / Real.log X ≤ δ := by
    apply (div_le_iff₀ (Real.log_pos hx)).mpr
    rw [← Real.log_rpow (zero_lt_one.trans hx)]
    exact Real.log_le_log hy (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  have hratio : (Nat.count (· ∈ A) (C * X + 1) : ℝ) / ((Y X : ℝ) + 1) ≤
      (X : ℝ) ^ (-(δ / 2)) := by
    calc
      _ ≤ (X : ℝ) ^ (δ / 2) / (X : ℝ) ^ δ :=
        div_le_div₀ (by positivity) hcount (by positivity) (Nat.lt_floor_add_one _).le
      _ = _ := by
        rw [← Real.rpow_sub (zero_lt_one.trans hx)]
        congr 1
        ring
  exact (truncated_preimage_div_le A (C * X + 1) hY₂ hYX).trans_lt
    (by linarith only [hsmall, hδε, hlog, hratio])

end ErdosSwarm.Erdos955
