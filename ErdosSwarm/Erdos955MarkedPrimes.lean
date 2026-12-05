import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Counts of marked prime divisors for the divisor window in Erdős problem 955

For a finite set of primes, the joint divisibility condition for each subset counts
the multiples of its product. Expanding the generating function over these subsets
gives an exact finite moment and a bound for the number of inputs above a threshold.
Equation (4) of `experiments/erdos955/divisor-window/NOTES.md` applies the tail
bound to the primes above a moving cutoff.
-/

namespace ErdosSwarm.Erdos955

open Finset

/-- The number of distinct members of `P` dividing `n`. -/
def markedPrimeCount (P : Finset ℕ) (n : ℕ) : ℕ := (P.filter (· ∣ n)).card

private theorem markedPrime_weight_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) (z : ℝ) :
    z ^ markedPrimeCount P n =
      ∑ S ∈ P.powerset, if (∏ p ∈ S, p) ∣ n then (z - 1) ^ S.card else 0 := by
  calc
    _ = ∏ _p ∈ P.filter (· ∣ n), (1 + (z - 1)) := by simp [markedPrimeCount]
    _ = ∑ S ∈ (P.filter (· ∣ n)).powerset, (z - 1) ^ S.card := by
      rw [prod_one_add]
      simp only [prod_const]
    _ = _ := by
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext S
      simp only [mem_powerset, mem_filter]
      constructor
      · intro hs
        have hSP : S ⊆ P := hs.trans (filter_subset _ _)
        exact ⟨hSP, prod_primes_dvd n (fun p hp => (hP p (hSP hp)).prime)
          (fun p hp => (mem_filter.mp (hs hp)).2)⟩
      · rintro ⟨hSP, hprod⟩ p hp
        exact mem_filter.mpr ⟨hSP hp, (dvd_prod_of_mem id hp).trans hprod⟩

/-- Exact generating function on `1 ≤ n ≤ X`, with the integer quotient for
every squarefree product, including the empty product. -/
theorem sum_pow_markedPrimeCount_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (X : ℕ) (z : ℝ) :
    ∑ n ∈ Ioc 0 X, z ^ markedPrimeCount P n =
      ∑ S ∈ P.powerset, (z - 1) ^ S.card * (↑(X / ∏ p ∈ S, p : ℕ) : ℝ) := by
  simp_rw [markedPrime_weight_eq P hP]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

/-- Dropping the floor in each nonnegative term bounds the moment by a product. -/
theorem sum_pow_markedPrimeCount_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (X : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    ∑ n ∈ Ioc 0 X, z ^ markedPrimeCount P n ≤
      (X : ℝ) * ∏ p ∈ P, (1 + (z - 1) / p) := by
  rw [sum_pow_markedPrimeCount_eq P hP, prod_one_add, mul_sum]
  apply sum_le_sum
  intro S _
  rw [prod_div_distrib, prod_const, ← Nat.cast_prod]
  calc
    _ ≤ (z - 1) ^ S.card * ((X : ℝ) / ↑(∏ p ∈ S, p)) :=
      mul_le_mul_of_nonneg_left Nat.cast_div_le (pow_nonneg (sub_nonneg.mpr hz) _)
    _ = _ := by ring

open scoped Classical in
/-- Exponential tail for a real threshold on the number of marked prime divisors. -/
theorem card_markedPrimeCount_gt_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (X : ℕ) {z : ℝ} (hz : 1 < z) (H : ℝ) :
    (((Ioc 0 X).filter fun n => H < (markedPrimeCount P n : ℝ)).card : ℝ) ≤
      (X : ℝ) * Real.exp ((z - 1) * (∑ p ∈ P, (p : ℝ)⁻¹) - H * Real.log z) := by
  let T := (Ioc 0 X).filter fun n => H < (markedPrimeCount P n : ℝ)
  have hz₀ := zero_lt_one.trans hz
  have hcount : (T.card : ℝ) * Real.exp (H * Real.log z) ≤
      ∑ n ∈ Ioc 0 X, z ^ markedPrimeCount P n := calc
    _ = ∑ _n ∈ T, Real.exp (H * Real.log z) := by simp
    _ ≤ ∑ n ∈ T, z ^ markedPrimeCount P n := by
      apply sum_le_sum
      intro n hn
      calc
        _ ≤ Real.exp ((markedPrimeCount P n : ℝ) * Real.log z) := by
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (mem_filter.mp hn).2.le (Real.log_pos hz).le)
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hz₀]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hprod : (∏ p ∈ P, (1 + (z - 1) / (p : ℝ))) ≤
      Real.exp ((z - 1) * ∑ p ∈ P, (p : ℝ)⁻¹) := by
    rw [mul_sum, Real.exp_sum]
    apply prod_le_prod
    · intro p _
      exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hz.le) (Nat.cast_nonneg p))
    · intro p _
      simpa only [div_eq_mul_inv, add_comm] using Real.add_one_le_exp ((z - 1) * (p : ℝ)⁻¹)
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  exact hcount.trans ((sum_pow_markedPrimeCount_le P hP X hz.le).trans
    (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg X)))

end ErdosSwarm.Erdos955
