import ErdosSwarm

/-! # Digit counts and positive moments of ordered Cantor representations -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset

example (n : ℕ) : sumRep radixCantor n =
    if 3 ∈ Nat.digits 4 n then 0 else 2 ^ (Nat.digits 4 n).count 1 :=
  sumRep_radixCantor_eq_digits n

example (p N : ℕ) (hp : 0 < p) :
    ∑ n ∈ range (4 * N), (sumRep radixCantor n) ^ p =
      (2 + 2 ^ p) * ∑ n ∈ range N, (sumRep radixCantor n) ^ p :=
  sum_pow_sumRep_radixCantor_four_mul p N hp

example (p k : ℕ) (hp : 0 < p) :
    ∑ n ∈ range (4 ^ k), (sumRep radixCantor n) ^ p = (2 + 2 ^ p) ^ k :=
  sum_pow_sumRep_radixCantor_pow_four p k hp

example (k : ℕ) :
    ∑ n ∈ range (2 * 4 ^ k), sumRep radixCantor n = 3 * 4 ^ k :=
  sum_sumRep_radixCantor_two_mul_pow_four k

example : sumRep radixCantor 0 = 1 ∧ sumRep radixCantor 3 = 0 ∧
    sumRep radixCantor 5 = 4 ∧ sumRep radixCantor 6 = 2 := by
  simp only [sumRep_radixCantor_eq_digits]
  decide

example (p : ℕ) (hp : 0 < p) :
    ∑ n ∈ range (4 * 0), (sumRep radixCantor n) ^ p = 0 := by
  rw [sum_pow_sumRep_radixCantor_four_mul p 0 hp, sum_range_zero, Nat.mul_zero]

example (p : ℕ) (hp : 0 < p) : ∑ n ∈ range 1, (sumRep radixCantor n) ^ p = 1 := by
  simpa only [pow_zero] using sum_pow_sumRep_radixCantor_pow_four p 0 hp

example : ∑ n ∈ range 2, sumRep radixCantor n = 3 :=
  sum_sumRep_radixCantor_two_mul_pow_four 0

example (k : ℕ) : ∑ n ∈ range (4 ^ k), sumRep radixCantor n = 4 ^ k := by
  simpa only [pow_one] using sum_pow_sumRep_radixCantor_pow_four 1 k (by decide)

example (k : ℕ) : ∑ n ∈ range (4 ^ k), (sumRep radixCantor n) ^ 2 = 6 ^ k :=
  sum_pow_sumRep_radixCantor_pow_four 2 k (by decide)

#print axioms mem_baseFourDigitsLT_iff_mod_div
#print axioms four_mul_add_mem_baseFourDigitsLT
#print axioms sumRep_radixCantor_eq_digits
#print axioms sum_pow_sumRep_radixCantor_four_mul
#print axioms sum_pow_sumRep_radixCantor_pow_four
#print axioms sum_sumRep_radixCantor_two_mul_pow_four
