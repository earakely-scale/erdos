import FormalConjectures.ErdosProblems.«1099»
import ErdosSwarm.Erdos1099Ratio
import ErdosSwarm.Erdos673Tao

/-!
# Bounds for the sum of consecutive divisor ratios in Erdős problem 1099

The logarithms of the consecutive ratios telescope to `log n`. There are
`n.divisors.card - 1` ratios, and the sum of their squared increments is
`Erdos1099.h 2 n`. The two finite-sum estimates in `Erdos1099Ratio` therefore
give the lower bound and control the error in the ratio-sum variant.
-/

namespace ErdosSwarm.Erdos1099

open Filter

/-- The first divisor of a positive natural number is one. -/
theorem nth_dvd_zero {n : ℕ} (hn : 0 < n) : Nat.nth (· ∣ n) 0 = 1 := by
  simpa [Nat.count_one, hn.ne'] using (Nat.nth_count (p := (· ∣ n)) (one_dvd n))

/-- The last divisor of a positive natural number is the number itself. -/
theorem nth_dvd_last {n : ℕ} (hn : 0 < n) : Nat.nth (· ∣ n) (n.divisors.card - 1) = n := by
  have hc : Nat.count (· ∣ n) (n + 1) = n.divisors.card := by
    rw [Nat.count_eq_card_filter_range, Nat.filter_dvd_eq_divisors hn.ne']
  rw [Nat.count_succ_eq_succ_count (p := (· ∣ n)) (dvd_refl n)] at hc
  simp [← hc]

/-- Every divisor at an index below the divisor count is positive. -/
theorem nth_dvd_pos {n i : ℕ} (hn : 0 < n) (hi : i < n.divisors.card) :
    0 < Nat.nth (· ∣ n) i := by
  apply Nat.pos_of_dvd_of_pos _ hn
  exact Nat.nth_mem_of_lt_card (Erdos673.finite_dvd hn) (by rwa [Erdos673.card_toFinset_dvd hn])

private theorem divisor_pos_on_range {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i ≤ n.divisors.card - 1) :
    0 < (Nat.nth (· ∣ n) i : ℝ) := by
  have hc := (Nat.nonempty_divisors.mpr hn.ne').card_pos
  exact_mod_cast nth_dvd_pos hn (by omega : i < n.divisors.card)

private theorem log_endpoints {n : ℕ} (hn : 0 < n) :
    ((n.divisors.card - 1 : ℕ) : ℝ) + Real.log (Nat.nth (· ∣ n) (n.divisors.card - 1)) -
      Real.log (Nat.nth (· ∣ n) 0) = n.divisors.card - 1 + Real.log n := by
  have hc := (Nat.nonempty_divisors.mpr hn.ne').card_pos
  simp [nth_dvd_last hn, nth_dvd_zero hn, Nat.cast_sub hc]

/-- For positive `n`, the sum of its consecutive divisor ratios is at least
`τ(n) - 1 + log n`. -/
theorem ratio_sum_ge {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) - 1 + Real.log n ≤
      ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i := by
  rw [← log_endpoints hn, Fin.sum_univ_eq_sum_range
    (fun i => (Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i)]
  exact le_sum_ratio (fun i => (Nat.nth (· ∣ n) i : ℝ)) _ (divisor_pos_on_range hn)

/-- The squared increments of consecutive divisor ratios bound the centered ratio sum. -/
theorem ratio_sum_sub_le_h {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) (i + 1) : ℝ) / Nat.nth (· ∣ n) i) -
      n.divisors.card - Real.log n ≤ _root_.Erdos1099.h 2 n - 1 := by
  have hmono (i : ℕ) (hi : i < n.divisors.card - 1) :
      (Nat.nth (· ∣ n) i : ℝ) ≤ Nat.nth (· ∣ n) (i + 1) := by
    exact_mod_cast Nat.nth_le_nth_of_lt_card (Erdos673.finite_dvd hn) (Nat.le_succ i)
      (by rw [Erdos673.card_toFinset_dvd hn]; omega)
  have h := sum_ratio_le (fun i => (Nat.nth (· ∣ n) i : ℝ)) _ (divisor_pos_on_range hn) hmono
  rw [log_endpoints hn, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h
  simp only [_root_.Erdos1099.h, Real.rpow_two]
  linarith only [h]

/-- Specializing the main problem to exponent two yields its ratio-sum variant. -/
theorem ratio_sum_of_erdos_1099 :
    (type_of% @_root_.Erdos1099.erdos_1099) →
      type_of% @_root_.Erdos1099.erdos_1099.variants.ratio_sum := by
  intro h
  obtain ⟨C, hC⟩ := h 2 (by norm_num)
  refine ⟨C - 1, (hC.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  intro n ⟨hbound, hn⟩
  exact (ratio_sum_sub_le_h hn).trans (sub_le_sub_right hbound 1)

end ErdosSwarm.Erdos1099
