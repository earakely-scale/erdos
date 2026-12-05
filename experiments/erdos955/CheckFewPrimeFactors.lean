import ErdosSwarm

/-! Root-import checks for the bounded-prime-factor case of Erdős #955. -/

namespace CheckFewPrimeFactors

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

example (K j : ℕ) : HasBuckDensityZero {n : ℕ | (s^[j] n).primeFactors.card ≤ K} :=
  hasBuckDensityZero_card_primeFactors_iterate_s_le K j

example : HasBuckDensityZero {n : ℕ | n.primeFactors.card ≤ 0} :=
  hasBuckDensityZero_card_primeFactors_le 0

example : {n : ℕ | n.primeFactors.card ≤ 0} = {0, 1} := by
  ext n
  simp

example : {n : ℕ | (s^[0] n).primeFactors.card ≤ 2}.HasDensity 0 :=
  (hasBuckDensityZero_card_primeFactors_iterate_s_le 2 0).hasDensity_zero

example : HasBuckDensityZero {n : ℕ | (s^[2] n).primeFactors.card ≤ 2} :=
  hasBuckDensityZero_card_primeFactors_iterate_s_le 2 2

-- Troupe’s prime-factor variant of #955 uses the arithmetic function that counts distinct factors.
example (K j : ℕ) :
    {n : ℕ | ArithmeticFunction.cardDistinctFactors (s^[j] n) ≤ K}.HasDensity 0 := by
  simpa only [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors,
    List.card_toFinset] using (hasBuckDensityZero_card_primeFactors_iterate_s_le K j).hasDensity_zero

example : distinctOddSemiprimes.HasDensity 0 :=
  hasBuckDensityZero_distinctOddSemiprimes.hasDensity_zero

example (j : ℕ) : HasBuckDensityZero {n : ℕ | s^[j] n ∈ distinctOddSemiprimes} :=
  hasBuckDensityZero_preimage_iterate_s_distinctOddSemiprimes j

example (p : ℕ) (hp : p.Prime) : (2 * p).primeFactors.card ≤ 2 :=
  card_primeFactors_mul_primes_le_two Nat.prime_two hp

-- Zero and one have no prime factors. At 225 the count includes 3 and 5 once apiece.
example : (0 : ℕ).primeFactors.card = 0 ∧ (1 : ℕ).primeFactors.card = 0 ∧
    225 = 3 ^ 2 * 5 ^ 2 ∧ (225 : ℕ).primeFactors = {3, 5} ∧ (225 : ℕ).primeFactors.card = 2 := by
  decide +kernel

-- Two aliquot steps from 12 reach the distinct odd semiprime 15.
example : s 12 = 16 ∧ s 16 = 15 ∧ s^[2] 12 ∈ distinctOddSemiprimes := by
  refine ⟨by decide +kernel, by decide +kernel, 3, 5, ?_⟩
  decide +kernel

#print axioms hasBuckDensityZero_no_prime_divides_once_in_residueClass
#print axioms hasBuckDensityZero_card_primeFactors_le
#print axioms hasBuckDensityZero_card_primeFactors_iterate_s_le
#print axioms card_primeFactors_mul_primes_le_two
#print axioms hasBuckDensityZero_distinctOddSemiprimes
#print axioms hasBuckDensityZero_preimage_iterate_s_distinctOddSemiprimes

end CheckFewPrimeFactors
