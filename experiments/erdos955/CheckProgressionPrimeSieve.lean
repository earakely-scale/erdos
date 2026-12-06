import ErdosSwarm

/-! Root-import checks for the sieve on one residue class. -/

namespace CheckProgressionPrimeSieve

open ErdosSwarm.Erdos955 Finset

private def primesInClass (q Y u H a : ℕ) : Finset ℕ :=
  (Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p ∧ p ≡ a [MOD q]

example : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ Y : ℕ, 2 ≤ Y → ∀ u H a : ℕ,
    ((primesInClass q Y u H a).card : ℝ) ≤
      C * ((H : ℝ) / (q.totient * Real.log Y) + q * Real.sqrt Y) :=
  exists_prime_translated_progression_bound

example {q Y : ℕ} (hq : 0 < q) (hY : 2 ≤ Y) (u H a : ℕ) :
    ((primesInClass q Y u H a).card : ℝ) ≤
      16 * H / (q.totient * Real.log Y) + ((q : ℝ) / q.totient) * Real.sqrt Y + 1 :=
  card_prime_translated_progression_le_totient hq hY u H a

example (Y u H a : ℕ) :
    primesInClass 1 Y u H a = (Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p := by
  ext p
  simp [primesInClass, Nat.modEq_one]

example (q Y u a : ℕ) : primesInClass q Y u 0 a = ∅ := by simp [primesInClass]

-- Both endpoints of (5,17] are prime and congruent to 1 modulo 4.
-- Moving the threshold to 13 and then to 17 tests strictness at equality.
example : primesInClass 4 2 5 12 1 = {13, 17} := by decide +kernel
example : primesInClass 4 13 5 12 1 = {17} := by decide +kernel
example : primesInClass 4 17 5 12 1 = ∅ := by decide +kernel
example : primesInClass 4 2 5 12 9 = {13, 17} := by decide +kernel

-- Here q exceeds Y. The nonunit class 3 modulo 6 contains the prime 3.
example : primesInClass 6 2 0 9 3 = {3} := by decide +kernel
example : primesInClass 6 2 0 9 0 = ∅ := by decide +kernel

-- For q=6 and Y=5, the row value 6·1+7=13 survives. Translate its index
-- by 2+5i. Exactly φ(6)=2 of the six translated values avoid 2, 3 and 5.
example : (((range 6).image (fun i => 1 + (2 + 5 * i))).filter (Nat.Coprime 30)) = {13, 23} := by
  decide +kernel

#print axioms card_rough_translated_interval_le_sqrt
#print axioms card_rough_affine_le_sieve
#print axioms card_prime_translated_progression_le_totient
#print axioms card_prime_translated_progression_le
#print axioms exists_prime_translated_progression_bound

end CheckProgressionPrimeSieve
