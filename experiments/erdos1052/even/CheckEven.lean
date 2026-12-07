import ErdosSwarm

/-!
# Check: Erdős #1052, `even_of_isUnitaryPerfect`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1052/even/CheckEven.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1052.even_of_isUnitaryPerfect :=
  ErdosSwarm.Results.erdos_1052_even

section Literal

open Erdos1052

-- The same statement, written out token for token as in FC 1052.lean.
example (n : ℕ) (hn : IsUnitaryPerfect n) : Even n := ErdosSwarm.Results.erdos_1052_even n hn

-- The definitions, unfolded.
example (n : ℕ) : properUnitaryDivisors n = {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)} :=
  rfl
example (n : ℕ) : IsUnitaryPerfect n ↔ ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n := Iff.rfl

-- Odd numbers are never unitary perfect.
example (n : ℕ) (hn : Odd n) : ¬ IsUnitaryPerfect n := fun h =>
  (Nat.not_even_iff_odd.2 hn) (ErdosSwarm.Results.erdos_1052_even n h)

-- The FC test values 6, 60 and 90 are even, as they must be.
example : Even 6 ∧ Even 60 ∧ Even 90 :=
  ⟨ErdosSwarm.Results.erdos_1052_even 6 isUnitaryPerfect_6,
    ErdosSwarm.Results.erdos_1052_even 60 isUnitaryPerfect_60,
    ErdosSwarm.Results.erdos_1052_even 90 isUnitaryPerfect_90⟩

end Literal

section Usigma

open ErdosSwarm.Erdos1052

-- `σ*` on small values: `σ*(n) = 2n` for the unitary perfect `6, 60, 90`.
example : usigma 6 = 12 ∧ usigma 60 = 120 ∧ usigma 90 = 180 := by decide

-- `σ*(n)` is the sum of the proper unitary divisors plus `n`.
example : usigma 90 = (∑ i ∈ Erdos1052.properUnitaryDivisors 90, i) + 90 :=
  usigma_eq_sum_add (by norm_num)

-- The splitting `σ*(p ^ k m) = (1 + p ^ k) σ*(m)`, e.g. `p = 3, k = 2, m = 10`.
example : usigma (3 ^ 2 * 10) = (1 + 3 ^ 2) * usigma 10 :=
  usigma_prime_pow_mul Nat.prime_three (by norm_num) (by norm_num) (by norm_num)
example : usigma (3 ^ 2 * 10) = 180 ∧ (1 + 3 ^ 2) * usigma 10 = 180 := by decide

-- `σ*` of odd numbers `> 1` is even, e.g. `σ*(45) = 1 + 5 + 9 + 45 = 60`.
example : usigma 45 = 60 := by decide
example : Even (usigma 45) := even_usigma (by decide) (by norm_num)

end Usigma

#print axioms ErdosSwarm.Results.erdos_1052_even
#print axioms ErdosSwarm.Erdos1052.usigma_prime_pow_mul
