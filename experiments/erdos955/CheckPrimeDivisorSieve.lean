import ErdosSwarm

/-! Root-import checks for the finite sieve and the sum-of-divisors corollary. -/

namespace CheckPrimeDivisorSieve

open Finset ErdosSwarm.Erdos955
open scoped ArithmeticFunction.sigma

example : ((range 9).filter (fun n => 3 ∣ n → 9 ∣ n)) = {0, 1, 2, 4, 5, 7, 8} := by
  decide +kernel

example : {n : ℕ | 3 ∣ n → 9 ∣ n}.HasDensity (7 / 9) := by
  have h := hasDensity_no_prime_divides_once_finset {3} (by decide)
  norm_num at h ⊢
  exact h

example : Nat.count (fun n : ℕ => (3 ∣ n → 9 ∣ n) ∧ (7 ∣ n → 49 ∣ n)) 441 = 301 := by
  have h := count_no_prime_divides_once {3, 7} (by decide)
  norm_num [prod_insert] at h
  exact h

example {P : Set ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (htail : ∀ (Y : ℕ) (B : ℝ), ∃ S : Finset ℕ,
      (∀ p ∈ S, p ∈ P ∧ Y < p) ∧ B < ∑ p ∈ S, (p : ℝ)⁻¹)
    (Y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (M : ℕ) (d : ℝ), (∀ p ∈ S, p ∈ P ∧ Y < p) ∧ 0 < M ∧
      Function.Periodic (fun n : ℕ => ∀ p ∈ S, p ∣ n → p ^ 2 ∣ n) M ∧
      {n : ℕ | ∀ p ∈ S, p ∣ n → p ^ 2 ∣ n}.HasDensity d ∧ d < ε := by
  obtain ⟨S, hS, d, hd, hden⟩ := exists_finset_no_prime_divides_once_density_lt hp htail Y hε
  exact ⟨S, _, d, hS, prod_pos (fun p h => pow_pos (hp p (hS p h).1).pos 2),
    periodic_no_prime_divides_once S, hden, hd⟩

example : {n : ℕ | ¬1 ∣ σ 1 n}.HasDensity 0 :=
  hasDensity_zero_not_dvd_sigma_one (by decide)

example : {n : ℕ | ¬12 ∣ σ 1 n}.HasDensity 0 :=
  hasDensity_zero_not_dvd_sigma_one (by decide)

example : 12 ∣ σ 1 22 :=
  succ_dvd_sigma_one_of_prime_dvd_once (p := 11) (by decide) (by decide) (by decide)

#print axioms periodic_no_prime_divides_once
#print axioms count_no_prime_divides_once
#print axioms hasDensity_no_prime_divides_once_finset
#print axioms exists_finset_no_prime_divides_once_density_lt
#print axioms hasDensity_zero_no_prime_divides_once
#print axioms succ_dvd_sigma_one_of_prime_dvd_once
#print axioms hasDensity_zero_not_dvd_sigma_one

end CheckPrimeDivisorSieve
