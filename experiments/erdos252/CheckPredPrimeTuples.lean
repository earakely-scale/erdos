import ErdosSwarm

/-! The reduced prime-tuple hypothesis for Erdős #252. -/

open ErdosSwarm.Erdos252
open scoped Nat

example : type_of% @irrational_of_pred_prime_tuples =
    (∀ {k : ℕ}, 2 ≤ k → (∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}) →
      Irrational (_root_.Erdos252.erdos_252_sum k)) := rfl

private abbrev PrimeTuples (s : ℕ) : Prop :=
  ∀ (a : Fin s → ℕ+) (b : Fin s → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}

example (hp : PrimeTuples 1) : Irrational (_root_.Erdos252.erdos_252_sum 2) :=
  irrational_of_pred_prime_tuples le_rfl hp

example (hp : PrimeTuples 3) : Irrational (_root_.Erdos252.erdos_252_sum 4) :=
  irrational_of_pred_prime_tuples (by decide) hp

example (hp : PrimeTuples 4) : Irrational (_root_.Erdos252.erdos_252_sum 5) :=
  irrational_of_pred_prime_tuples (by decide) hp

example (hp : PrimeTuples 3) (M N : ℕ) :
    ∃ n ≥ N, (4 !) ^ 4 ∣ n ∧ 4 * M ! ∣ n ∧
      ∀ j ∈ Finset.Ico 1 4, (n / j + 1).Prime :=
  stirling_pattern_of_pred_prime_tuples (by decide) hp M N

/-- The first three cofactors are prime. The fourth is `5 · 265421` and is coprime to `4!`. -/
example : (4 !) ^ 4 ∣ 5308416 ∧ 4 * 4 ! ∣ 5308416 ∧
    (∀ j ∈ Finset.Ico 1 4, (5308416 / j + 1).Prime) ∧
    Nat.Coprime (5308416 / 4 + 1) (4 !) ∧ ¬ (5308416 / 4 + 1).Prime := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · intro j hj
    obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ico.mp hj
    interval_cases j <;> norm_num
  · norm_num

#print axioms ErdosSwarm.Erdos252.irrational_of_pred_prime_tuples
#print axioms ErdosSwarm.Erdos252.stirling_pattern_of_pred_prime_tuples
