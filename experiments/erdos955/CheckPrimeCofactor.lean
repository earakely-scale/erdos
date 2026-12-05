import ErdosSwarm

/-! # Root-import checks for the prime-cofactor bound in Erdős problem 955 -/

namespace CheckPrimeCofactor

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)
open scoped ArithmeticFunction.sigma

example {m p : ℕ} (hp : p.Prime) (hpm : ¬p ∣ m) :
    s (m * p) = p * s m + σ 1 m :=
  s_mul_prime_of_not_dvd hp hpm

example {m p q : ℕ} (hm : 1 < m) (hp : p.Prime) (hq : q.Prime)
    (hpm : ¬p ∣ m) (hqm : ¬q ∣ m) (hlt : p < q) :
    s (m * p) < s (m * q) :=
  (s_mul_prime_lt_iff hm hp hq hpm hqm).2 hlt

open scoped Classical in
example (X Y : ℕ) (B : Finset ℕ) :
    ((Ioc 0 X).filter fun n => s n ∈ B ∧
      ∃ m p : ℕ, n = m * p ∧ 1 < m ∧ p.Prime ∧ Y < p ∧ ¬p ∣ m).card ≤
      X / (Y + 1) * B.card :=
  card_filter_exists_prime_cofactor_le X Y B

example (X Y : ℕ) : primeCofactorInputs X Y ∅ = ∅ := by
  simp [primeCofactorInputs]

example (Y : ℕ) (B : Finset ℕ) : primeCofactorInputs 0 Y B = ∅ := by
  simp [primeCofactorInputs]

example (X : ℕ) (B : Finset ℕ) : primeCofactorInputs X X B = ∅ := by
  apply card_eq_zero.mp
  simpa [Nat.div_eq_of_lt (Nat.lt_succ_self X)] using card_primeCofactorInputs_le X X B

example (X : ℕ) (B : Finset ℕ) : (primeCofactorInputs X 0 B).card ≤ X * B.card := by
  simpa using card_primeCofactorInputs_le X 0 B

-- At n = 10 the input may equal X, while its prime factor must strictly exceed Y.
example : primeCofactorInputs 10 4 {8} = {10} := by decide +kernel
example : primeCofactorInputs 9 4 {8} = ∅ := by decide +kernel
example : primeCofactorInputs 10 5 {8} = ∅ := by decide +kernel

-- Both inputs have aliquot sum 17. The input 55 has two eligible prime factors, 5 and 11.
example : primeCofactorInputs 55 3 {17} = {39, 55} := by decide +kernel
example : primeCofactorInputs 54 3 {17} = {39} := by decide +kernel
example : primeCofactorInputs 55 10 {17} = {39, 55} := by decide +kernel
example : primeCofactorInputs 55 11 {17} = {39} := by decide +kernel

-- The only prime factor of 49 occurs twice, and the cofactor of a prime input is one.
example : 49 ∉ primeCofactorInputs 49 3 {8} := by decide +kernel
example : 13 ∉ primeCofactorInputs 13 3 {1} := by decide +kernel

#print axioms s_mul_prime_of_not_dvd
#print axioms s_mul_prime_lt_iff
#print axioms mem_primeCofactorInputs
#print axioms card_primeCofactorInputs_le
#print axioms card_filter_exists_prime_cofactor_le

end CheckPrimeCofactor
