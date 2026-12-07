import ErdosSwarm

/-! The two conditional cubic statements and the exact prefix at the prime pair 37, 73. -/

open ErdosSwarm.Erdos252
open scoped Nat ArithmeticFunction.sigma

example (h : ∀ N : ℕ, ∃ n ≥ N, (4 * n + 1).Prime ∧ (8 * n + 1).Prime) :
    Irrational (_root_.Erdos252.erdos_252_sum 3) :=
  k_eq_three_of_prime_pairs h

example (h : ∀ (a : Fin 2 → ℕ+) (b : Fin 2 → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i : Fin 2, (a i * n + b i).Prime}) :
    (∀ N : ℕ, ∃ n ≥ N, (4 * n + 1).Prime ∧ (8 * n + 1).Prime) ∧
      (type_of% @_root_.Erdos252.erdos_252.variants.k_eq_three) :=
  ⟨prime_pairs_of_prime_tuples h, k_eq_three_of_prime_tuples h⟩

-- The first prime pair at or above the stated cutoff has q = 37, p = 73.
example : (5414 : ℝ) + 1 / 8 ≤ sigmaTailPrefix 3 73 ∧
    sigmaTailPrefix 3 73 ≤ 5414 + 1 - 1 / 8 :=
  cubic_prime_pair_prefix (n := 9) (by decide) (by decide) (by decide)

-- Directly evaluate the same three terms, including the composite argument 75.
example : sigmaTailPrefix 3 73 = 5414 + 100139 / 202575 := by
  have h₀ : σ 3 73 = 389018 := by decide +kernel
  have h₁ : σ 3 74 = 455886 := by decide +kernel
  have h₂ : σ 3 75 = 441028 := by decide +kernel
  norm_num [sigmaTailPrefix, sigmaTailTerm, Finset.sum_range_succ, h₀, h₁, h₂, Nat.factorial]

#print axioms sigma_three_le
#print axioms cubic_prime_pair_prefix
#print axioms prime_pairs_of_prime_tuples
#print axioms k_eq_three_of_prime_pairs
#print axioms k_eq_three_of_prime_tuples
