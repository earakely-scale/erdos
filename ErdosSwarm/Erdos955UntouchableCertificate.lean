import ErdosSwarm.Erdos955UntouchableGcdSum
import Mathlib.Data.Finset.NatDivisors

/-!
# An integer certificate for untouchable gcd classes

A prime-power factorization of the modulus gives one exponent vector for each
divisor. While visiting a vector we accumulate its divisor, the sum of its
divisors, and the totient of its complementary divisor. Rounding down the
contribution of each even abundant divisor gives an integer numerator whose
quotient by the chosen scale bounds the lower natural density of untouchables.

The pinned Formal Conjectures statement for Erdős #418 attributes the lower
bound `0.06` to Chen and Zhao, *Nonaliquot numbers* (2011).
-/

namespace ErdosSwarm.Erdos955.UntouchableCertificate

open Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma

/-- The modulus described by a list of prime bases and their exponents. -/
def modulus (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun pe => pe.1 ^ pe.2).prod

private theorem modulus_pos {factors : List (ℕ × ℕ)}
    (hp : ∀ pe ∈ factors, Nat.Prime pe.1) : 0 < modulus factors := by
  apply List.prod_pos
  intro x hx
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
  exact pow_pos (hp pe hpe).pos _

private def primePowerTotient (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => p ^ k * (p - 1)

private theorem primePowerTotient_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primePowerTotient p k = (p ^ k).totient := by
  cases k with
  | zero => simp [primePowerTotient]
  | succ k => exact (Nat.totient_prime_pow_succ hp k).symm

/-- Sum a function of the three accumulated integers over the exponent tree.
The initial accumulators for the full tree are all one. -/
def sumRows (f : ℕ → ℕ → ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], d, sigma, count => f d sigma count
  | (p, a) :: factors, d, sigma, count =>
    ∑ e ∈ range (a + 1), sumRows f factors (d * p ^ e)
      (sigma * ((p ^ (e + 1) - 1) / (p - 1)))
      (count * primePowerTotient p (a - e))

private theorem sum_divisors_coprime_mul {m n : ℕ} (hc : m.Coprime n) (g : ℕ → ℕ) :
    ∑ d ∈ (m * n).divisors, g d =
      ∑ x ∈ m.divisors, ∑ y ∈ n.divisors, g (x * y) := by
  -- Coprimality makes multiplication an embedding of the two divisor sets' product.
  rw [hc.divisors_mul, sum_map]
  exact (sum_attach _ (fun xy : ℕ × ℕ => g (xy.1 * xy.2))).trans (sum_product _ _ _)

/-- Summing over the exponent tree visits each divisor of the remaining modulus
exactly once, multiplying the initial accumulators by the divisor, its divisor
sum, and the complementary totient. -/
theorem sumRows_eq_sum_divisors (f : ℕ → ℕ → ℕ → ℕ) (factors : List (ℕ × ℕ))
    (hp : ∀ pe ∈ factors, Nat.Prime pe.1) (hdist : (factors.map Prod.fst).Nodup)
    (d sigma count : ℕ) :
    sumRows f factors d sigma count =
      ∑ x ∈ (modulus factors).divisors,
        f (d * x) (sigma * σ 1 x) (count * (modulus factors / x).totient) := by
  induction factors generalizing d sigma count with
  | nil => simp [sumRows, modulus]
  | cons pe factors ih =>
    obtain ⟨p, a⟩ := pe
    obtain ⟨hpnot, htail⟩ := List.nodup_cons.mp hdist
    have hprime : p.Prime := hp (p, a) List.mem_cons_self
    have hprimes (q : ℕ × ℕ) (hq : q ∈ factors) := hp q (List.mem_cons_of_mem _ hq)
    have hc : p.Coprime (modulus factors) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro n hn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hprime (hprimes q hq)).mpr
        (fun heq => hpnot (List.mem_map.mpr ⟨q, hq, heq.symm⟩))
    have hmod : modulus ((p, a) :: factors) = p ^ a * modulus factors := rfl
    rw [sumRows, hmod, sum_divisors_coprime_mul (hc.pow_left a), Nat.sum_divisors_prime_pow hprime]
    apply sum_congr rfl
    intro e he
    rw [ih hprimes htail]
    apply sum_congr rfl
    intro x hx
    have hexp : e ≤ a := Nat.le_of_lt_succ (mem_range.mp he)
    have hdiv := Nat.dvd_of_mem_divisors hx
    have hxCop : (p ^ e).Coprime x := (hc.pow_left e).coprime_dvd_right hdiv
    have hcoCop : (p ^ (a - e)).Coprime (modulus factors / x) :=
      (hc.pow_left _).coprime_dvd_right (Nat.div_dvd_of_dvd hdiv)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hxCop,
      ArithmeticFunction.sigma_one_apply_prime_pow hprime, Nat.geomSum_eq hprime.two_le,
      Nat.mul_div_mul_comm (Nat.pow_dvd_pow p hexp) hdiv, Nat.pow_div hexp hprime.pos,
      Nat.totient_mul hcoCop, primePowerTotient_eq hprime]
    simp only [Nat.mul_assoc]

/-- Rounded contribution of one exponent vector, in units of `1/Q`.
An odd or nonabundant divisor contributes zero. -/
def roundedTerm (Q M d sigma count : ℕ) : ℕ :=
  let aliquot := sigma - d
  if Even d ∧ d < aliquot then
    Q * count * (aliquot - d) / (M * aliquot)
  else 0

/-- Integer numerator for the density bound, computed directly from the factors. -/
def numerator (Q : ℕ) (factors : List (ℕ × ℕ)) : ℕ :=
  sumRows (roundedTerm Q (modulus factors)) factors 1 1 1

/-- Each even abundant divisor occurs once with its true aliquot sum and
complementary totient. Integer division rounds every summand down separately. -/
theorem numerator_eq_sum (Q : ℕ) (factors : List (ℕ × ℕ))
    (hp : ∀ pe ∈ factors, Nat.Prime pe.1) (hdist : (factors.map Prod.fst).Nodup) :
    numerator Q factors = ∑ d ∈ evenAbundantDivisors (modulus factors),
      Q * (modulus factors / d).totient * (s d - d) / (modulus factors * s d) := by
  unfold numerator
  rw [sumRows_eq_sum_divisors _ _ hp hdist]
  simp only [one_mul, roundedTerm, sigma_one_eq_s_add, Nat.add_sub_cancel,
    evenAbundantDivisors, sum_filter]

private theorem roundedTerm_le {Q M d : ℕ} (hQ : 0 < Q) (hM : 0 < M) (hab : d < s d) :
    ((Q * (M / d).totient * (s d - d) / (M * s d) : ℕ) : ℝ) / Q ≤
      ((M / d).totient : ℝ) / M * (1 - (d : ℝ) / s d) := by
  apply (div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg Q)).trans
  simp only [Nat.cast_mul, Nat.cast_sub hab.le]
  have hQ' : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hs' : (s d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hab).ne'
  exact le_of_eq (by field_simp)

/-- Dividing the computed numerator by its positive scale gives a certified
lower bound on the lower natural density of untouchable numbers. -/
theorem le_lowerDensity {Q : ℕ} (hQ : 0 < Q) (factors : List (ℕ × ℕ))
    (hp : ∀ pe ∈ factors, Nat.Prime pe.1) (hdist : (factors.map Prod.fst).Nodup) :
    (numerator Q factors : ℝ) / Q ≤ {y : ℕ | y.IsUntouchable}.lowerDensity := by
  let M := modulus factors
  have hM : 0 < M := modulus_pos hp
  have hD {d : ℕ} (hd : d ∈ evenAbundantDivisors M) : d ∣ M ∧ Even d ∧ d < s d :=
    ⟨Nat.dvd_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  rw [numerator_eq_sum _ _ hp hdist, Nat.cast_sum, sum_div]
  exact (sum_le_sum fun d hd => roundedTerm_le hQ hM (hD hd).2.2).trans
    (sum_le_lowerDensity_untouchable hM _ (fun _ hd => (hD hd).1)
      (fun _ hd => (hD hd).2.1) (fun _ hd => (hD hd).2.2))

end ErdosSwarm.Erdos955.UntouchableCertificate
