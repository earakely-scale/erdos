import ErdosSwarm

/-! # Root-import checks for the factorized untouchable certificate -/

namespace CheckUntouchableCertificate

open ErdosSwarm.Erdos955
open UntouchableCertificate
open _root_.Erdos955 (s)

example (Q : ℕ) (factors : List (ℕ × ℕ))
    (hp : ∀ pe ∈ factors, Nat.Prime pe.1) (hdist : (factors.map Prod.fst).Nodup) :
    numerator Q factors = ∑ d ∈ evenAbundantDivisors (modulus factors),
      Q * (modulus factors / d).totient * (s d - d) / (modulus factors * s d) :=
  numerator_eq_sum Q factors hp hdist

example {Q : ℕ} (hQ : 0 < Q) (factors : List (ℕ × ℕ))
    (hp : ∀ pe ∈ factors, Nat.Prime pe.1) (hdist : (factors.map Prod.fst).Nodup) :
    (numerator Q factors : ℝ) / Q ≤ {y : ℕ | y.IsUntouchable}.lowerDensity :=
  le_lowerDensity hQ factors hp hdist

private def factors12 : List (ℕ × ℕ) := [(2, 2), (3, 1)]
private def factors60 : List (ℕ × ℕ) := [(2, 2), (3, 1), (5, 1)]
private def factors5040 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1)]

example : modulus [] = 1 ∧ numerator (10 ^ 9) [] = 0 := by decide +kernel
example : modulus factors12 = 12 ∧ numerator (10 ^ 9) factors12 = 20833333 := by decide +kernel
example : modulus factors60 = 60 ∧ numerator (10 ^ 9) factors60 = 31866280 := by decide +kernel

private theorem numerator5040 : numerator (10 ^ 9) factors5040 = 50191320 := by decide +kernel

example : modulus factors5040 = 5040 := by decide +kernel

-- Changing the order and inserting a distinct prime with exponent zero preserve the rows.
example : numerator (10 ^ 9) [(5, 1), (7, 0), (3, 1), (2, 2)] = 31866280 := by decide +kernel

-- At scale one, every individual contribution at modulus 60 rounds down to zero.
example : numerator 1 factors60 = 0 := by decide +kernel

example : (50191320 / 1000000000 : ℝ) ≤ {y : ℕ | y.IsUntouchable}.lowerDensity := by
  have h := le_lowerDensity (Q := 10 ^ 9) (by decide) factors5040
    (by decide +kernel) (by decide +kernel)
  rw [numerator5040] at h
  exact_mod_cast h

example : modulus factorsThrough43 = 18839176317604843200 := by decide +kernel

example : numerator (10 ^ 9) factorsThrough43 = 60126877 := numerator_factorsThrough43

example : (3 / 50 : ℝ) ≤ {n : ℕ | n.IsUntouchable}.lowerDensity :=
  three_div_50_le_lowerDensity_untouchable

#print axioms numerator_eq_sum
#print axioms le_lowerDensity
#print axioms numerator_factorsThrough43
#print axioms three_div_50_le_lowerDensity_untouchable

end CheckUntouchableCertificate
