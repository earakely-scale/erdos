import ErdosSwarm.Erdos955CoprimeCofactor

/-!
# Approximating the aliquot ratio by a gcd

For positive inputs, replacing n by gcd(M,n) loses precisely the reciprocals
of those divisors of n that do not divide M. If every positive integer
through Y divides M, summing this loss over the first X positive inputs costs
at most X/Y.
-/

namespace ErdosSwarm.Erdos955

open Finset
open _root_.Erdos955 (s)
open scoped Classical

/-- The sum of the proper divisors divided by the input, with value zero at zero. -/
noncomputable def aliquotRatio (n : ℕ) : ℝ := (s n : ℝ) / n

private theorem aliquotRatio_eq_sum_inv_sub_one {n : ℕ} (hn : 0 < n) :
    aliquotRatio n = (∑ d ∈ n.divisors, (d : ℝ)⁻¹) - 1 := by
  rw [← sigma_div_eq_sum_inv hn, sigma_one_eq_s_add, Nat.cast_add, add_div,
    div_self (Nat.cast_ne_zero.mpr hn.ne'), add_sub_cancel_right]
  rfl

/-- The error in the gcd approximation is exactly the sum of the missing reciprocals. -/
theorem aliquotRatio_sub_gcd_eq_sum (M : ℕ) {n : ℕ} (hn : 0 < n) :
    aliquotRatio n - aliquotRatio (M.gcd n) =
      ∑ d ∈ n.divisors \ (M.gcd n).divisors, (d : ℝ)⁻¹ := by
  rw [aliquotRatio_eq_sum_inv_sub_one hn,
    aliquotRatio_eq_sum_inv_sub_one (Nat.gcd_pos_of_pos_right M hn),
    sum_sdiff_eq_sub (Nat.divisors_subset_of_dvd hn.ne' (Nat.gcd_dvd_right M n))]
  ring

/-- The gcd approximation gives a lower bound at every positive input. -/
theorem aliquotRatio_gcd_le (M : ℕ) {n : ℕ} (hn : 0 < n) :
    aliquotRatio (M.gcd n) ≤ aliquotRatio n := by
  apply sub_nonneg.mp
  rw [aliquotRatio_sub_gcd_eq_sum M hn]
  positivity

/-- The total loss over the positive inputs through X is at most X/Y when M
is divisible by every positive integer through Y. -/
theorem sum_aliquotRatio_sub_gcd_le (X : ℕ) {M Y : ℕ} (hY : 0 < Y)
    (hM : ∀ d, 0 < d → d ≤ Y → d ∣ M) :
    ∑ n ∈ Ioc 0 X, (aliquotRatio n - aliquotRatio (M.gcd n)) ≤ (X : ℝ) / Y := by
  have htail : ∑ d ∈ Ioc Y X, (d : ℝ)⁻¹ ^ 2 ≤ (Y : ℝ)⁻¹ := by
    by_cases hYX : Y ≤ X
    · simpa only [inv_pow] using
        (sum_Ioc_inv_sq_le_sub (α := ℝ) hY.ne' hYX).trans (sub_le_self _ (by positivity))
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hYX), sum_empty]
      positivity
  calc
    _ ≤ ∑ n ∈ Ioc 0 X, ∑ d ∈ Ioc Y X, if d ∣ n then (d : ℝ)⁻¹ else 0 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
      rw [aliquotRatio_sub_gcd_eq_sum M hn0, ← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro d hd
      obtain ⟨hdn, hdg⟩ := mem_sdiff.mp hd
      have hdiv := Nat.dvd_of_mem_divisors hdn
      have hlarge : Y < d := by
        by_contra! hsmall
        exact hdg (Nat.mem_divisors.mpr
          ⟨Nat.dvd_gcd (hM d (Nat.pos_of_mem_divisors hdn) hsmall) hdiv,
            (Nat.gcd_pos_of_pos_right M hn0).ne'⟩)
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlarge, (Nat.le_of_dvd hn0 hdiv).trans hnX⟩, hdiv⟩
    _ ≤ _ := sum_reciprocal_divisors_Ioc_le X Y
    _ ≤ (X : ℝ) * (Y : ℝ)⁻¹ := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg X)
    _ = _ := (div_eq_mul_inv _ _).symm

/-- Count each input whose gcd approximation has error at least ε, including equality. -/
theorem card_aliquotRatio_sub_gcd_ge_le (X : ℕ) {M Y : ℕ} (hY : 0 < Y)
    (hM : ∀ d, 0 < d → d ≤ Y → d ∣ M) {ε : ℝ} (hε : 0 < ε) :
    (((Ioc 0 X).filter (fun n => ε ≤ aliquotRatio n - aliquotRatio (M.gcd n))).card : ℝ)
      ≤ X / ((Y : ℝ) * ε) := by
  let B := (Ioc 0 X).filter fun n => ε ≤ aliquotRatio n - aliquotRatio (M.gcd n)
  rw [← div_div]
  apply (le_div_iff₀ hε).mpr
  calc
    (B.card : ℝ) * ε = ∑ _ ∈ B, ε := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ B, (aliquotRatio n - aliquotRatio (M.gcd n)) :=
      sum_le_sum fun _ hn => (mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Ioc 0 X, (aliquotRatio n - aliquotRatio (M.gcd n)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ =>
        sub_nonneg.mpr (aliquotRatio_gcd_le M (mem_Ioc.mp hn).1)
    _ ≤ _ := sum_aliquotRatio_sub_gcd_le X hY hM

/-- Uniform strict-cutoff version of the cardinality bound for positive inputs. -/
theorem partialDensity_aliquotRatio_sub_gcd_ge_le (X : ℕ) {M Y : ℕ} (hY : 0 < Y)
    (hM : ∀ d, 0 < d → d ≤ Y → d ∣ M) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | 0 < n ∧ ε ≤ aliquotRatio n - aliquotRatio (M.gcd n)}.partialDensity Set.univ X
      ≤ 1 / ((Y : ℝ) * ε) := by
  rw [partialDensity_eq_filter]
  by_cases hX : X = 0
  · simp only [hX, Nat.cast_zero, div_zero]
    positivity
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX))).mpr
  calc
    _ ≤ (((Ioc 0 X).filter (fun n => ε ≤ aliquotRatio n - aliquotRatio (M.gcd n))).card : ℝ) := by
      apply Nat.cast_le.mpr (card_le_card _)
      intro n hn
      obtain ⟨hnX, hn0, he⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, (mem_range.mp hnX).le⟩, he⟩
    _ ≤ _ := card_aliquotRatio_sub_gcd_ge_le X hY hM hε
    _ = _ := by ring

end ErdosSwarm.Erdos955
