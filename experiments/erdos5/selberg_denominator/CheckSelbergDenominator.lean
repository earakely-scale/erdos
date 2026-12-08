import ErdosSwarm

/-! Root-import checks for the truncated prime-pair Selberg denominator. -/

open Finset ErdosSwarm.Erdos5

namespace CheckSelbergDenominator

example (R : ℕ) : primePairSieveModulus R = ∏ p ∈ R.primesLE.filter (2 < ·), p := rfl

example (h R z : ℕ) : primePairSelbergDenom h R z =
    ∑ d ∈ (primePairSieveModulus R).divisors with d ≤ z,
      ∏ p ∈ d.primeFactors, (rootCount h p : ℝ) / (p - (rootCount h p : ℝ)) := rfl

example {h R : ℕ} (hh : 0 < h) (hR : 2 ≤ R) :
    Real.log ((R : ℝ) + 1) ^ 2 ≤
      8 * primePairWeight h * primePairSelbergDenom h R (R ^ 8) :=
  log_sq_le_eight_mul_primePairSelbergDenom hh hR

example : sieveOddPrimes 2 = ∅ := by decide +kernel

private theorem modulus_two : primePairSieveModulus 2 = 1 := by decide +kernel

example (h : ℕ) {z : ℕ} (hz : 1 ≤ z) : primePairSelbergDenom h 2 z = 1 := by
  simp [primePairSelbergDenom, modulus_two, sum_filter, hz]

example (h : ℕ) : primePairSelbergDenom h 2 0 = 0 := by
  simp [primePairSelbergDenom, modulus_two, sum_filter]

private theorem modulus_three : primePairSieveModulus 3 = 3 := by decide +kernel

private theorem denom_at_three (h : ℕ) {z : ℕ} (hz : 3 ≤ z) :
    primePairSelbergDenom h 3 z = 1 + primePairSelbergFactor h 3 := by
  have hd : (3 : ℕ).divisors = {1, 3} := by decide +kernel
  have hp : (3 : ℕ).primeFactors = {3} := by decide +kernel
  have hz1 : 1 ≤ z := by omega
  simp [primePairSelbergDenom, modulus_three, hd, sum_filter, hp, hz1, hz]

example {z : ℕ} (hz : 3 ≤ z) : primePairSelbergDenom 1 3 z = 3 := by
  rw [denom_at_three 1 hz, primePairSelbergFactor, rootCount_prime (by decide : Nat.Prime 3)]
  norm_num

example {z : ℕ} (hz : 3 ≤ z) : primePairSelbergDenom 3 3 z = 3 / 2 := by
  rw [denom_at_three 3 hz, primePairSelbergFactor, rootCount_prime (by decide : Nat.Prime 3)]
  norm_num

example (h : ℕ) : primePairSelbergDenom h 3 2 = 1 := by
  have hd : (3 : ℕ).divisors.filter (· ≤ 2) = {1} := by decide +kernel
  simp [primePairSelbergDenom, modulus_three, hd]

/-- The `R ^ 8` cutoff can omit a divisor of the full modulus. -/
example : 37 ^ 8 < primePairSieveModulus 37 := by decide +kernel

#print axioms ErdosSwarm.Erdos5.log_sq_le_eight_mul_primePairSelbergDenom

end CheckSelbergDenominator
