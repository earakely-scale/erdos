import ErdosSwarm

/-!
# Fixture for Erdős #453 (Pomerance)

Root-only check (`import ErdosSwarm`): the Results entry has exactly FC's type, the literal
FC statement follows, and the supporting-line step is checked on small cases.
-/

open ErdosSwarm.Erdos453

/-- The Results entry and the literal FC statement. -/
example : type_of% @_root_.Erdos453.erdos_453 := ErdosSwarm.Results.erdos_453

open Erdos453 in
example : ¬ EventuallyHasPrimeWitness := not_eventuallyHasPrimeWitness

/-- The same with `EventuallyHasPrimeWitness` unfolded, as in FC 453.lean. -/
example : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ i : ℕ, i < n ∧
      (Nat.nth Nat.Prime n) ^ (2 : ℕ) <
        Nat.nth Nat.Prime (n + i) * Nat.nth Nat.Prime (n - i) :=
  not_eventuallyHasPrimeWitness

/-- The positive form: arbitrarily large `n` with `p_{n+i} p_{n-i} ≤ p_n²` for all `i ≤ n`. -/
example (N : ℕ) : ∃ n, N ≤ n ∧ ∀ i ≤ n,
    Nat.nth Nat.Prime (n + i) * Nat.nth Nat.Prime (n - i) ≤ Nat.nth Nat.Prime n ^ 2 :=
  exists_nth_prime_mul_le_sq N

/-- The general supporting-line lemma. -/
example (a : ℕ → ℝ) (hub : ∀ B : ℝ, ∃ k, B < a k)
    (hsub : ∀ s : ℝ, 0 < s → ∀ c : ℝ, ∃ K, ∀ k ≥ K, a k - s * k < c) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∃ s : ℝ, ∀ k : ℕ, a k ≤ a n + s * ((k : ℝ) - n) :=
  exists_supporting_ge a hub hsub N

/-- Small cases. At `n = 2` (`p = 5`) no `i ≤ 2` is a witness: `7·3 = 21` and `11·2 = 22`
are at most `25`. At `n = 1` (`p = 3`), `i = 0` gives `9 ≤ 9` but `i = 1` is a witness:
`5·2 = 10 > 9`. -/
example : ∀ i ≤ 2,
    Nat.nth Nat.Prime (2 + i) * Nat.nth Nat.Prime (2 - i) ≤ Nat.nth Nat.Prime 2 ^ 2 := by
  intro i hi
  interval_cases i <;>
    simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
      Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]

example : Nat.nth Nat.Prime 1 ^ 2 < Nat.nth Nat.Prime (1 + 1) * Nat.nth Nat.Prime (1 - 1) := by
  simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

/-- The growth inputs for `a k = log p_k`. -/
example (B : ℝ) : ∃ k, B < Real.log (Nat.nth Nat.Prime k : ℝ) := log_nth_prime_unbounded B
example (s : ℝ) (hs : 0 < s) (c : ℝ) :
    ∃ K, ∀ k ≥ K, Real.log (Nat.nth Nat.Prime k : ℝ) - s * k < c :=
  log_nth_prime_sub_lt s hs c

#print axioms ErdosSwarm.Results.erdos_453
#print axioms not_eventuallyHasPrimeWitness
#print axioms exists_nth_prime_mul_le_sq
#print axioms exists_supporting_ge
