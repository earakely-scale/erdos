import ErdosSwarm

/-! Root-import checks for Troupe's sum-of-two-squares theorem. -/

namespace CheckAliquotTwoSquares

open Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

example {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) : q ^ 2 ∣ s 1 := by
  rw [_root_.Erdos955.s_one]
  exact prime_sq_dvd_of_dvd_sum_two_squares hq hq4 ⟨0, 0, rfl⟩ (dvd_zero q)

example : 3 ^ 2 ∣ (18 : ℕ) :=
  prime_sq_dvd_of_dvd_sum_two_squares (by decide) (by decide) ⟨3, 3, rfl⟩ (by decide)

example : ¬∃ a b : ℕ, 6 = a ^ 2 + b ^ 2 := fun h =>
  (by decide : ¬3 ^ 2 ∣ (6 : ℕ))
    (prime_sq_dvd_of_dvd_sum_two_squares (by decide) (by decide) h (by decide))

private theorem aliquot_sieve_density (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) :
    {n : ℕ | ∀ q ∈ S, q ∣ s n → q ^ 2 ∣ s n}.HasDensity
      (∏ q ∈ S, (1 - (q : ℝ)⁻¹ + (q : ℝ)⁻¹ ^ 2)) := by
  have hm : 0 < ∏ q ∈ S, q ^ 2 := prod_pos fun q hq => pow_pos (hp q hq).pos 2
  have h := hasDensity_aliquot_of_periodic hm (periodic_no_prime_divides_once S)
    (hasDensity_no_prime_divides_once_finset S hp)
  exact h

example : {n : ℕ | 3 ∣ s n → 9 ∣ s n}.HasDensity (7 / 9) := by
  have h := aliquot_sieve_density {3} (by decide)
  norm_num at h ⊢
  exact h

example : {n : ℕ | (3 ∣ s n → 9 ∣ s n) ∧ (7 ∣ s n → 49 ∣ s n)}.HasDensity (301 / 441) := by
  have h := aliquot_sieve_density {3, 7} (by decide)
  norm_num [prod_insert] at h ⊢
  exact h

example : type_of% @Erdos955.erdos_955.variants.troupe_sum_of_two_squares :=
  ErdosSwarm.Results.erdos_955_variants_troupe_sum_of_two_squares

#print axioms hasDensity_zero_of_arbitrarily_small_supersets
#print axioms hasDensity_aliquot_of_periodic
#print axioms prime_sq_dvd_of_dvd_sum_two_squares
#print axioms hasDensity_zero_aliquot_sum_two_squares
#print axioms ErdosSwarm.Results.erdos_955_variants_troupe_sum_of_two_squares

end CheckAliquotTwoSquares
