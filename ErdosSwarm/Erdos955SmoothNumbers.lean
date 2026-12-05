import ErdosSwarm.Erdos30Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.SmoothNumbers

/-!
# Smooth inputs and large prime squares for Erdős problem 955

Two exceptional sets occur when counting aliquot preimages by a large prime factor.
The first consists of smooth inputs. Above `√X` each contributes at least half of
`log X` to the sum of their logarithms. The second consists of inputs divisible by
the square of a prime above the cutoff.
-/

namespace ErdosSwarm.Erdos955

open Finset ArithmeticFunction

/-- The multiples of primes up to `Y` already contribute their logarithms to `log (Y!)`. -/
private theorem sum_log_div_prime_pred_le {Y : ℕ} (hY : 0 < Y) :
    ∑ p ∈ Y.primesLE, Real.log p / (↑(p - 1) : ℝ) ≤ 4 * Real.log Y := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hY : (0 : ℝ) < Y)).mp
  calc
    _ = ∑ p ∈ Y.primesLE, (Y : ℝ) * (Real.log p / ↑(p - 1)) := mul_sum ..
    _ ≤ ∑ p ∈ Y.primesLE, 4 * (Λ p * (↑(Y / p) : ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpY, hprime⟩ := Nat.mem_primesLE.mp hp
      have hp₂ := hprime.two_le
      have hquot : 1 ≤ Y / p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa using hpY)
      -- Both p ≤ 2(p − 1) and ⌊Y/p⌋ + 1 ≤ 2⌊Y/p⌋ contribute a factor of two.
      have hcount : Y ≤ 4 * (Y / p) * (p - 1) := calc
        Y ≤ p * (Y / p + 1) := (Nat.lt_mul_div_succ Y hprime.pos).le
        _ ≤ (2 * (p - 1)) * (2 * (Y / p)) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
      have hreal : (Y : ℝ) ≤ 4 * (↑(Y / p) : ℝ) * ↑(p - 1) := by exact_mod_cast hcount
      rw [vonMangoldt_apply_prime hprime, ← mul_div_assoc]
      apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p - 1) : (0 : ℝ) < ↑(p - 1))).2
      calc
        _ ≤ (4 * (↑(Y / p) : ℝ) * ↑(p - 1)) * Real.log p :=
          mul_le_mul_of_nonneg_right hreal (Real.log_natCast_nonneg p)
        _ = _ := by ring
    _ ≤ 4 * Real.log (Y.factorial : ℝ) := by
      rw [← mul_sum, ErdosSwarm.Erdos30.log_factorial_eq_sum (le_refl Y)]
      gcongr
      intro p hp
      exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
    _ ≤ 4 * ((Y : ℝ) * Real.log Y) := by
      have hpow : (Y.factorial : ℝ) ≤ (Y : ℝ) ^ Y := by exact_mod_cast Y.factorial_le_pow
      simpa only [Real.log_pow] using
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hpow) (by norm_num : (0 : ℝ) ≤ 4)
    _ = _ := by ring

/-- In a set of distinct smooth inputs up to `X`, the total exponent of each prime
is bounded by its exponent in `X!`. -/
private theorem sum_log_smooth_le {X Y : ℕ} {S : Finset ℕ} (hY : 0 < Y)
    (hS : S ⊆ Nat.smoothNumbersUpTo X (Y + 1)) :
    ∑ n ∈ S, Real.log n ≤ 4 * X * Real.log Y := by
  have hI : S ⊆ Ico 1 (X + 1) := by
    intro n hn
    obtain ⟨hnX, hsmooth⟩ := Nat.mem_smoothNumbersUpTo.mp (hS hn)
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hsmooth),
      Nat.lt_succ_of_le hnX⟩
  have hval (p : ℕ) : ∑ n ∈ S, n.factorization p ≤ X.factorial.factorization p := by
    rw [← prod_Ico_id_eq_factorial,
      Nat.factorization_prod_apply (fun _ hn => Nat.ne_zero_of_lt (mem_Ico.mp hn).1)]
    exact sum_le_sum_of_subset hI
  calc
    _ = ∑ n ∈ S, ∑ p ∈ Y.primesLE, (n.factorization p : ℝ) * Real.log p := by
      apply sum_congr rfl
      intro n hn
      rw [Real.log_nat_eq_sum_factorization]
      apply Finsupp.sum_of_support_subset
      · simpa only [Nat.support_factorization, Nat.primesLE] using
          Nat.primeFactors_subset_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp (hS hn)).2
      · simp
    _ = ∑ p ∈ Y.primesLE, (↑(∑ n ∈ S, n.factorization p) : ℝ) * Real.log p := by
      rw [sum_comm]
      simp only [Nat.cast_sum, sum_mul]
    _ ≤ ∑ p ∈ Y.primesLE, (X : ℝ) * (Real.log p / ↑(p - 1)) := by
      apply sum_le_sum
      intro p hp
      have hbound := (hval p).trans
        (Nat.factorization_factorial_le_div_pred (Nat.prime_of_mem_primesLE hp) X)
      have hreal : (↑(∑ n ∈ S, n.factorization p) : ℝ) ≤ (X : ℝ) / ↑(p - 1) :=
        (Nat.cast_le.mpr hbound).trans Nat.cast_div_le
      calc
        _ ≤ ((X : ℝ) / ↑(p - 1)) * Real.log p :=
          mul_le_mul_of_nonneg_right hreal (Real.log_natCast_nonneg p)
        _ = _ := by ring
    _ ≤ (X : ℝ) * (4 * Real.log Y) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_log_div_prime_pred_le hY) (Nat.cast_nonneg X)
    _ = _ := by ring

/-- Count positive integers at most `X` whose prime divisors are all at most `Y`. -/
theorem card_smoothNumbersUpTo_le_sqrt_add_log {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    ((Nat.smoothNumbersUpTo X (Y + 1)).card : ℝ) ≤
      Real.sqrt X + 8 * X * Real.log Y / Real.log X := by
  let S := Nat.smoothNumbersUpTo X (Y + 1)
  let small := S.filter fun n => n ≤ X.sqrt
  let large := S.filter fun n => ¬ n ≤ X.sqrt
  have hsmall : small ⊆ Ioc 0 X.sqrt := by
    intro n hn
    obtain ⟨hnS, hnle⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers
      (Nat.mem_smoothNumbersUpTo.mp hnS).2), hnle⟩
  have hsmall_card : (small.card : ℝ) ≤ Real.sqrt X := by
    have hcard : small.card ≤ X.sqrt := by simpa using card_le_card hsmall
    exact (Nat.cast_le.mpr hcard).trans Real.nat_sqrt_le_real_sqrt
  have hX : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlarge_card : (large.card : ℝ) ≤ 8 * X * Real.log Y / Real.log X := by
    apply (le_div_iff₀ (Real.log_pos hX)).2
    have hlogs : (large.card : ℝ) * (Real.log X / 2) ≤ ∑ n ∈ large, Real.log n := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro n hn
      have hnlarge : X.sqrt + 1 ≤ n := Nat.lt_of_not_ge (mem_filter.mp hn).2
      have hsqrt : Real.sqrt X ≤ (n : ℝ) :=
        Real.real_sqrt_le_nat_sqrt_succ.trans (by exact_mod_cast hnlarge)
      rw [← Real.log_sqrt (Nat.cast_nonneg X)]
      exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) hsqrt
    linarith only [hlogs, sum_log_smooth_le (by omega : 0 < Y)
      (show large ⊆ Nat.smoothNumbersUpTo X (Y + 1) from filter_subset _ _)]
  have hpartition : small.card + large.card = S.card :=
    S.card_filter_add_card_filter_not (fun n => n ≤ X.sqrt)
  change (S.card : ℝ) ≤ _
  rw [← hpartition, Nat.cast_add]
  exact add_le_add hsmall_card hlarge_card

/-- Inputs in `(0, X]` divisible by the square of some prime strictly above `Y`. -/
def largePrimeSquareInputs (X Y : ℕ) : Finset ℕ :=
  ((Ioc Y X).filter Nat.Prime).biUnion fun p => (Ioc 0 X).filter (p ^ 2 ∣ ·)

theorem mem_largePrimeSquareInputs {X Y n : ℕ} :
    n ∈ largePrimeSquareInputs X Y ↔ n ∈ Ioc 0 X ∧
      ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ^ 2 ∣ n := by
  simp only [largePrimeSquareInputs, mem_biUnion, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨p, ⟨⟨hYp, _⟩, hp⟩, hn, hdvd⟩
    exact ⟨hn, p, hp, hYp, hdvd⟩
  · rintro ⟨⟨hn, hnX⟩, p, hp, hYp, hdvd⟩
    have hpn := Nat.le_of_dvd hn ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd)
    exact ⟨p, ⟨⟨hYp, hpn.trans hnX⟩, hp⟩, ⟨hn, hnX⟩, hdvd⟩

/-- Positive inputs up to `X` divisible by a square with base greater than `Y`. -/
def largeSquareInputs (X Y : ℕ) : Finset ℕ :=
  (Ioc Y X).biUnion fun t => (Ioc 0 X).filter (t ^ 2 ∣ ·)

theorem mem_largeSquareInputs {X Y n : ℕ} :
    n ∈ largeSquareInputs X Y ↔ n ∈ Ioc 0 X ∧ ∃ t > Y, t ^ 2 ∣ n := by
  simp only [largeSquareInputs, mem_biUnion, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨t, ⟨hYt, _⟩, hn, hdvd⟩
    exact ⟨hn, t, hYt, hdvd⟩
  · rintro ⟨⟨hn, hnX⟩, t, hYt, hdvd⟩
    have htn := Nat.le_of_dvd hn ((dvd_pow_self t (by decide : 2 ≠ 0)).trans hdvd)
    exact ⟨t, ⟨hYt, htn.trans hnX⟩, ⟨hn, hnX⟩, hdvd⟩

/-- Sum the number of multiples of each square and bound the reciprocal-square tail. -/
theorem card_largeSquareInputs_le {X Y : ℕ} (hY : 0 < Y) (hYX : Y ≤ X) :
    ((largeSquareInputs X Y).card : ℝ) ≤ (X : ℝ) / Y := by
  have hcard : (largeSquareInputs X Y).card ≤ ∑ t ∈ Ioc Y X, X / t ^ 2 := calc
    _ ≤ ∑ t ∈ Ioc Y X, ((Ioc 0 X).filter (t ^ 2 ∣ ·)).card :=
      card_biUnion_le
    _ = _ := sum_congr rfl fun t _ => Nat.Ioc_filter_dvd_card_eq_div X (t ^ 2)
  calc
    _ ≤ (↑(∑ t ∈ Ioc Y X, X / t ^ 2) : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ ∑ t ∈ Ioc Y X, (X : ℝ) * ((t : ℝ) ^ 2)⁻¹ := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro t _
      rw [← Nat.cast_pow, ← div_eq_mul_inv]
      exact Nat.cast_div_le
    _ ≤ (X : ℝ) / Y := by
      rw [← mul_sum, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        ((sum_Ioc_inv_sq_le_sub (α := ℝ) hY.ne' hYX).trans
          (sub_le_self _ (by positivity))) (Nat.cast_nonneg X)

/-- The all-square tail also bounds inputs divisible by a large prime square. -/
theorem card_largePrimeSquareInputs_le {X Y : ℕ} (hY : 0 < Y) (hYX : Y ≤ X) :
    ((largePrimeSquareInputs X Y).card : ℝ) ≤ (X : ℝ) / Y := by
  apply le_trans (Nat.cast_le.mpr (card_le_card ?_)) (card_largeSquareInputs_le hY hYX)
  intro n hn
  obtain ⟨hnX, p, _, hYp, hdvd⟩ := mem_largePrimeSquareInputs.mp hn
  exact mem_largeSquareInputs.mpr ⟨hnX, p, hYp, hdvd⟩

open scoped Classical in
/-- The large-prime-square estimate with the prime witness stated directly. -/
theorem card_filter_exists_large_prime_sq_dvd_le {X Y : ℕ} (hY : 0 < Y) (hYX : Y ≤ X) :
    (((Ioc 0 X).filter fun n => ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ^ 2 ∣ n).card : ℝ) ≤
      (X : ℝ) / Y := by
  have heq : ((Ioc 0 X).filter fun n => ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ^ 2 ∣ n) =
      largePrimeSquareInputs X Y := by
    ext n
    rw [mem_filter, mem_largePrimeSquareInputs]
  rw [heq]
  exact card_largePrimeSquareInputs_le hY hYX

end ErdosSwarm.Erdos955
