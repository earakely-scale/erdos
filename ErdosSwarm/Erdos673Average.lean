import ErdosSwarm.Erdos673Tao
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 673: the average of `G n` tends to infinity

FC's `Erdos673.erdos_673.variants.average`: `(1 / X) ∑_{n ≤ X} G n → ∞`, which Erdős calls easy.

* Tao's accepted bound (`ErdosSwarm.Erdos673.tao`) with `m = 2` gives `τ(k) / 2 ≤ G (2k)`.
  Since `G ≥ 0`, `∑_{n ≤ X} G n ≥ ½ ∑_{k ≤ Y} τ(k)` with `Y = ⌊X / 2⌋`.
* Counting the pairs `d ∣ k ≤ Y` by `d` gives `∑_{k ≤ Y} τ(k) = ∑_{d ≤ Y} ⌊Y / d⌋`, which is at
  least `Y · H_Y - Y ≥ Y (log (Y + 1) - 1)`.
* For `X ≥ 2` we have `4Y ≥ X`, so the average is at least `(log (⌊X/2⌋ + 1) - 1) / 8`
  once that is nonnegative, and this lower bound tends to infinity.
-/

open _root_.Erdos673 Filter

namespace ErdosSwarm.Erdos673

/-- `G n` is a sum of nonnegative ratios. -/
lemma G_nonneg (n : ℕ) : 0 ≤ G n := by
  unfold G
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Tao's bound at `m = 2`: `τ(k) / 2 ≤ G (2k)` for `k ≥ 1`. -/
lemma card_divisors_div_two_le_G_two_mul {k : ℕ} (hk : 0 < k) :
    (k.divisors.card : ℝ) / 2 ≤ G (2 * k) := by
  have h := (tao (2 * k) 2 (by omega) (by norm_num) (dvd_mul_right 2 k)).1
  rwa [Nat.mul_div_cancel_left k two_pos, Nat.cast_ofNat] at h

/-- Double counting the pairs `d ∣ k` with `k ≤ Y`: `∑_{k ≤ Y} τ(k) = ∑_{d ≤ Y} ⌊Y / d⌋`. -/
theorem sum_card_divisors (Y : ℕ) :
    ∑ k ∈ Finset.Icc 1 Y, k.divisors.card = ∑ d ∈ Finset.Icc 1 Y, Y / d := by
  have h1 : ∀ k ∈ Finset.Icc 1 Y,
      k.divisors.card = ∑ d ∈ Finset.Icc 1 Y, if d ∣ k then 1 else 0 := by
    intro k hk
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    constructor
    · rintro ⟨hdk, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdk (by omega), (Nat.le_of_dvd (by omega) hdk).trans hk.2⟩,
        hdk⟩
    · rintro ⟨-, hdk⟩
      exact ⟨hdk, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_boole, Nat.cast_id, ← Nat.Ioc_filter_dvd_card_eq_div Y d]
  rfl

/-- `⌊Y / d⌋ ≥ Y / d - 1`, summed: `∑_{d ≤ Y} ⌊Y / d⌋ ≥ Y · H_Y - Y`. -/
lemma mul_harmonic_sub_le_sum_div (Y : ℕ) :
    (Y : ℝ) * (harmonic Y : ℝ) - Y ≤ ∑ d ∈ Finset.Icc 1 Y, ((Y / d : ℕ) : ℝ) := by
  have hH : (harmonic Y : ℝ) = ∑ d ∈ Finset.Icc 1 Y, (d : ℝ)⁻¹ := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hterm : ∀ d ∈ Finset.Icc 1 Y, (Y : ℝ) * (d : ℝ)⁻¹ - 1 ≤ ((Y / d : ℕ) : ℝ) := by
    intro d _
    have := Nat.sub_one_lt_floor ((Y : ℝ) / d)
    rw [Nat.floor_div_eq_div] at this
    rw [← div_eq_mul_inv]
    exact this.le
  calc (Y : ℝ) * (harmonic Y : ℝ) - Y
      = ∑ d ∈ Finset.Icc 1 Y, ((Y : ℝ) * (d : ℝ)⁻¹ - 1) := by
        rw [hH, Finset.sum_sub_distrib, Finset.mul_sum]
        simp
    _ ≤ ∑ d ∈ Finset.Icc 1 Y, ((Y / d : ℕ) : ℝ) := Finset.sum_le_sum hterm

/-- `∑_{k ≤ Y} τ(k) ≥ Y (log (Y + 1) - 1)`. -/
theorem mul_log_sub_le_sum_card_divisors (Y : ℕ) :
    (Y : ℝ) * (Real.log (Y + 1) - 1) ≤ ∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) := by
  have hcast : ∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ)
      = ∑ d ∈ Finset.Icc 1 Y, ((Y / d : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, sum_card_divisors]
  have hlog := log_add_one_le_harmonic Y
  push_cast at hlog
  rw [hcast]
  refine le_trans ?_ (mul_harmonic_sub_le_sum_div Y)
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  nlinarith

/-- The sum of `G` over `[1, X]` is at least half the divisor sum up to `⌊X / 2⌋`. -/
lemma half_sum_card_divisors_le_sum_G (X : ℕ) :
    (∑ k ∈ Finset.Icc 1 (X / 2), (k.divisors.card : ℝ)) / 2
      ≤ ∑ n ∈ Finset.Icc 1 X, G n := by
  have hsub : (Finset.Icc 1 (X / 2)).image (2 * ·) ⊆ Finset.Icc 1 X := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hinj : Set.InjOn (2 * ·) (Finset.Icc 1 (X / 2) : Set ℕ) :=
    fun a _ b _ h => by simpa using h
  calc (∑ k ∈ Finset.Icc 1 (X / 2), (k.divisors.card : ℝ)) / 2
      = ∑ k ∈ Finset.Icc 1 (X / 2), (k.divisors.card : ℝ) / 2 := by
        rw [Finset.sum_div]
    _ ≤ ∑ k ∈ Finset.Icc 1 (X / 2), G (2 * k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact card_divisors_div_two_le_G_two_mul (by simp at hk; omega)
    _ = ∑ n ∈ (Finset.Icc 1 (X / 2)).image (2 * ·), G n := (Finset.sum_image hinj).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 X, G n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => G_nonneg n

/-- Explicit form: for `X ≥ 2` with `log (⌊X/2⌋ + 1) ≥ 1`, the average of `G` over `[1, X]` is at
least `(log (⌊X/2⌋ + 1) - 1) / 8`. -/
theorem log_sub_div_eight_le_average {X : ℕ} (hX : 2 ≤ X)
    (hlog : 1 ≤ Real.log ((X / 2 : ℕ) + 1)) :
    (Real.log ((X / 2 : ℕ) + 1) - 1) / 8 ≤ (∑ n ∈ Finset.Icc 1 X, G n) / X := by
  set Y := X / 2 with hYdef
  have h4 : X ≤ 4 * Y := by omega
  have h4r : (X : ℝ) ≤ 4 * Y := by exact_mod_cast h4
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hdiv := mul_log_sub_le_sum_card_divisors Y
  have hG := half_sum_card_divisors_le_sum_G X
  rw [← hYdef] at hG
  rw [div_le_div_iff₀ (by norm_num) hXpos]
  have hL : 0 ≤ Real.log (Y + 1) - 1 := by linarith
  nlinarith

/-- **Erdős #673, `variants.average`**: `(1 / X) ∑_{n ≤ X} G n → ∞`. -/
theorem average : type_of% @_root_.Erdos673.erdos_673.variants.average := by
  have hY : Tendsto (fun X : ℕ => (((X / 2 : ℕ) : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_add_const_right _ 1 ?_
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact Filter.tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun X hX => by omega⟩
  have hL : Tendsto (fun X : ℕ => (Real.log (((X / 2 : ℕ) : ℝ) + 1) - 1) / 8) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num) ?_
    exact tendsto_atTop_add_const_right _ (-1) (Real.tendsto_log_atTop.comp hY)
  refine tendsto_atTop_mono' atTop ?_ hL
  have h1 : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (((X / 2 : ℕ) : ℝ) + 1) :=
    (Real.tendsto_log_atTop.comp hY).eventually_ge_atTop 1
  filter_upwards [h1, eventually_ge_atTop 2] with X hX1 hX2
  exact log_sub_div_eight_le_average hX2 hX1

end ErdosSwarm.Erdos673
