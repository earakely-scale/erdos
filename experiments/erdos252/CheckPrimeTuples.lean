import ErdosSwarm

/-! Erdős #252: the conditional `prime_tuples` export, its exact type, `k = 4`, and axioms. -/

open ErdosSwarm.Erdos252
open scoped Nat

/-- The export has exactly the Formal Conjectures type. -/
example : type_of% @ErdosSwarm.Results.erdos_252_variants_prime_tuples =
    type_of% @_root_.Erdos252.erdos_252.variants.prime_tuples := rfl

/-- The Formal Conjectures statement written out, checked against the export. -/
example : (∀ {k : ℕ}, 4 ≤ k → (∀ (a : Fin k → ℕ+)
    (b : Fin k → ℕ), (∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n | ∀ i : Fin k, (a i * n + b i).Prime} ) →
    Irrational (_root_.Erdos252.erdos_252_sum k)) =
    type_of% @_root_.Erdos252.erdos_252.variants.prime_tuples := rfl

/-- The `k = 4` specialization. -/
example (hp : ∀ (a : Fin 4 → ℕ+) (b : Fin 4 → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin 4, (a i * n + b i).Prime}) :
    Irrational (_root_.Erdos252.erdos_252_sum 4) :=
  ErdosSwarm.Results.erdos_252_variants_prime_tuples le_rfl hp

/-- The forms `((k!)^k / j)·m + 1` give arbitrarily large multiples `n` of `(k!)^k`
with every `n/j + 1` prime, here for `k = 4`. -/
example (hp : ∀ (a : Fin 4 → ℕ+) (b : Fin 4 → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin 4, (a i * n + b i).Prime}) (N : ℕ) :
    ∃ n ≥ N, 331776 ∣ n ∧ ∀ j ∈ Finset.Icc 1 4, (n / j + 1).Prime := by
  have hD : (4 ! : ℕ) ^ 4 = 331776 := by norm_num [Nat.factorial]
  simpa [hD] using stirling_pattern_of_prime_tuples hp N

/-- The general theorem also covers `k = 2` and `k = 3`. -/
example (hp : ∀ (a : Fin 3 → ℕ+) (b : Fin 3 → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin 3, (a i * n + b i).Prime}) :
    Irrational (_root_.Erdos252.erdos_252_sum 3) :=
  prime_tuples_of_two_le (by norm_num) hp

#print axioms ErdosSwarm.Results.erdos_252_variants_prime_tuples
#print axioms ErdosSwarm.Erdos252.prime_tuples
#print axioms ErdosSwarm.Erdos252.prime_tuples_of_two_le
#print axioms ErdosSwarm.Erdos252.irrational_of_prefix_near_nonint
#print axioms ErdosSwarm.Erdos252.stirling_pattern_of_prime_tuples
#print axioms ErdosSwarm.Erdos252.prime_tuples_of_stirling_approx
