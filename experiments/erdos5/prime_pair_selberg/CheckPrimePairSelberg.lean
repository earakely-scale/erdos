import ErdosSwarm

/-! Root-import checks for the prime-pair specialization of the Selberg sieve. -/

open Finset ErdosSwarm.Erdos5

namespace CheckPrimePairSelberg

/-- The local density is `ν_h(d) = ρ_h(d) / d`, with the accepted root count. -/
example (h d : ℕ) : primePairNu h d = (rootCount h d : ℝ) / d := rfl

example (h R : ℕ) : (primePairSieve h R).prodPrimes = ∏ p ∈ R.primesLE.filter (2 < ·), p := rfl

example (h R : ℕ) : (primePairSieve h R).nu = primePairNu h := rfl

example (h : ℕ) : (primePairNu h).IsMultiplicative := primePairNu_isMultiplicative h

example (h R i j : ℕ) : (primePairSieve h R).nu (i.lcm j) =
    (rootCount h (i.lcm j) : ℝ) / (i.lcm j : ℕ) := rfl

/-- The Selberg denominator of the Mathlib sieve is the accepted-style `primePairSelbergDenom`. -/
example (h R z : ℕ) :
    ∑ l ∈ (primePairSieve h R).prodPrimes.divisors with l ≤ z,
      (primePairSieve h R).selbergTerms l = primePairSelbergDenom h R z :=
  sum_selbergTerms_primePairSieve h R z

example {h R d : ℕ} (hd : d ∣ primePairSieveModulus R) :
    ((primePairSieve h R).nu d)⁻¹ ≤ d := primePairSieve_nu_inv_le hd

/- `d = 1`. -/

example (h : ℕ) : primePairNu h 1 = 1 := by simp [primePairNu_apply, rootCount_one]

example (h R : ℕ) : (primePairSieve h R).selbergTerms 1 = 1 := by
  rw [selbergTerms_primePairSieve (one_dvd _)]
  simp

/- An odd prime dividing the shift: `p = 3`, `h = 3`, so `ρ = 1`, `ν = 1/3`, term `1/2`. -/

private theorem modulus_three : primePairSieveModulus 3 = 3 := by decide +kernel

example : primePairNu 3 3 = 1 / 3 := by
  rw [primePairNu_apply, rootCount_prime Nat.prime_three]
  norm_num

example : (primePairSieve 3 3).selbergTerms 3 = 1 / 2 := by
  rw [selbergTerms_primePairSieve (by rw [modulus_three]), Nat.Prime.primeFactors Nat.prime_three,
    prod_singleton, primePairSelbergFactor, rootCount_prime Nat.prime_three]
  norm_num

/- An odd prime not dividing the shift: `p = 3`, `h = 1`, so `ρ = 2`, `ν = 2/3`, term `2`. -/

example : primePairNu 1 3 = 2 / 3 := by
  rw [primePairNu_apply, rootCount_prime Nat.prime_three]
  norm_num

example : (primePairSieve 1 3).selbergTerms 3 = 2 := by
  rw [selbergTerms_primePairSieve (by rw [modulus_three]), Nat.Prime.primeFactors Nat.prime_three,
    prod_singleton, primePairSelbergFactor, rootCount_prime Nat.prime_three]
  norm_num

/- `R = 2`: no odd primes, so the modulus is `1` and the support is `{1}`. -/

private theorem modulus_two : primePairSieveModulus 2 = 1 := by decide +kernel

example (h : ℕ) : (primePairSieve h 2).prodPrimes = 1 := modulus_two

example : primePairSieveSupport 2 (2 ^ 8) = {1} := by
  simp [primePairSieveSupport, modulus_two]

/- The closing arithmetic, from the main-term identity and the weighted count. -/

example {X h R : ℕ} (hh : 0 < h) (hR : 2 ≤ R) {M : ℝ}
    (hM : M = 1 / primePairSelbergDenom h R (R ^ 8))
    (hcount : (primePairCount X h : ℝ) ≤ R + (X + 1) * M + ((R ^ 8 : ℕ) : ℝ) ^ 6) :
    (primePairCount X h : ℝ) ≤
      (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h / (Real.log ((R : ℝ) + 1)) ^ 2 +
        (R : ℝ) ^ 48 :=
  primePairCount_le_of_quadratic hh hR hM hcount

/- The finite prime-pair estimate, with no auxiliary hypotheses. -/

example : ∀ X h R : ℕ, 0 < h → 2 ≤ R →
    (primePairCount X h : ℝ) ≤ (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h /
      (Real.log ((R : ℝ) + 1)) ^ 2 + (R : ℝ) ^ 48 :=
  primePairCount_le_selberg

/- It is the hypothesis of the accepted cutoff module. -/
example : FinitePrimePairSieveBound := finitePrimePairSieveBound

/- At `R = 2` (empty odd-prime set, support `{1}`). -/
example (X h : ℕ) (hh : 0 < h) :
    (primePairCount X h : ℝ) ≤ 2 + 8 * ((X : ℝ) + 1) * primePairWeight h /
      (Real.log 3) ^ 2 + 2 ^ 48 := by
  have := primePairCount_le_selberg X h 2 hh le_rfl
  norm_num at this ⊢
  exact this

/- The moduli of the weighted-square and denominator modules agree. -/
example (R : ℕ) : oddPrimorial R = primePairSieveModulus R :=
  oddPrimorial_eq_primePairSieveModulus R

/- Consequences, now without hypotheses. -/
example : PrimePairBound primePairWeight 80001 := primePairBound_primePairWeight

example : type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci := erdos_ricci_unconditional

end CheckPrimePairSelberg

#print axioms ErdosSwarm.Erdos5.primePairCount_le_selberg
#print axioms ErdosSwarm.Erdos5.finitePrimePairSieveBound
#print axioms ErdosSwarm.Erdos5.primePairBound_primePairWeight
#print axioms ErdosSwarm.Erdos5.erdos_ricci_unconditional
#print axioms ErdosSwarm.Erdos5.primePairCount_le_of_components
#print axioms ErdosSwarm.Erdos5.sum_selbergTerms_primePairSieve
