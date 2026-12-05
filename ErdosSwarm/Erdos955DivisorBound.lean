import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# A uniform divisor bound for Erdős problem 955

For every positive real `δ`, the divisor count is at most `C * n ^ δ` for all
positive integers `n`. In the prime factorization, only primes below
`2 ^ (1 / δ)` can require a constant in the estimate for their exponent.
-/

namespace ErdosSwarm.Erdos955

open Finset

/-- A single constant bounds the exponent factor for all the small primes. -/
private theorem exists_add_one_le_const_mul_pow {r : ℝ} (hr : 1 < r) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ B * r ^ k := by
  let B := max 1 (r - 1)⁻¹
  have hB : 1 ≤ B := le_max_left ..
  have hBr : 1 ≤ B * (r - 1) :=
    (div_le_iff₀ (sub_pos.mpr hr)).mp (by simp [B, one_div])
  refine ⟨B, hB, fun k => ?_⟩
  calc
    (k : ℝ) + 1 ≤ B * (1 + k * (r - 1)) := by
      nlinarith only [hB, mul_le_mul_of_nonneg_left hBr (Nat.cast_nonneg k)]
    _ ≤ B * r ^ k := mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow (by linarith : -1 ≤ r) k) (zero_le_one.trans hB)

/-- The divisor-count bound `τ(n) ≤ Cδ n^δ`, with the constant chosen before `n`. -/
theorem exists_divisors_card_le_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨B, hB, hsmall⟩ :=
    exists_add_one_le_const_mul_pow (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hδ)
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ δ⁻¹)
  let weight (p : ℕ) : ℝ := if p < M then B else 1
  have hfactor (p k : ℕ) (hp : 2 ≤ p) :
      (k : ℝ) + 1 ≤ weight p * ((p : ℝ) ^ δ) ^ k := by
    by_cases h : p < M
    · simp only [weight, if_pos h]
      have hbase : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hδ.le
      exact (hsmall k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hbase k) (zero_le_one.trans hB))
    · simp only [weight, if_neg h, one_mul]
      have hlarge : 2 ≤ (p : ℝ) ^ δ :=
        (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg p) hδ).mp
          (hM.trans (Nat.cast_le.mpr (le_of_not_gt h)))
      calc
        (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast k.lt_two_pow_self.succ_le
        _ ≤ ((p : ℝ) ^ δ) ^ k := pow_le_pow_left₀ (by norm_num) hlarge k
  refine ⟨B ^ M, one_le_pow₀ hB, fun n hn => ?_⟩
  have hn₀ : n ≠ 0 := by omega
  have hweights : ∏ p ∈ n.primeFactors, weight p ≤ B ^ M := by
    have hsubset : n.primeFactors.filter (· < M) ⊆ range M :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simp only [weight, ← prod_filter, prod_const]
    exact pow_le_pow_right₀ hB (by simpa using card_le_card hsubset)
  have hpowers :
      (∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ n.factorization p) = (n : ℝ) ^ δ := by
    simp_rw [Real.rpow_pow_comm (Nat.cast_nonneg _) δ]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn₀).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      simp [Nat.card_divisors hn₀]
    _ ≤ ∏ p ∈ n.primeFactors, (weight p * ((p : ℝ) ^ δ) ^ n.factorization p) :=
      prod_le_prod (fun _ _ => by positivity) fun p hp =>
        hfactor p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ B ^ M * (n : ℝ) ^ δ := by
      rw [prod_mul_distrib, hpowers]
      exact mul_le_mul_of_nonneg_right hweights (by positivity)

/-- One constant controls every positive input up to every cutoff `X`. Taking `X = n`
recovers the pointwise estimate with this same constant. -/
theorem exists_divisors_card_le_cutoff_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X n : ℕ, 1 ≤ n → n ≤ X →
      (n.divisors.card : ℝ) ≤ C * (X : ℝ) ^ δ := by
  obtain ⟨C, hC, h⟩ := exists_divisors_card_le_mul_rpow hδ
  refine ⟨C, hC, fun X n hn hnX => (h n hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hnX) hδ.le) (zero_le_one.trans hC)

end ErdosSwarm.Erdos955
