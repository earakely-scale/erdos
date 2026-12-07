import ErdosSwarm

/-! Exact statement and explicit cofactors for the prime-tuple construction in Erdős #252. -/

open ErdosSwarm.Erdos252
open scoped Nat

example : type_of% @stirling_pattern_with_prescribed_factor =
    (∀ {k d : ℕ}, 2 ≤ k → 1 ≤ d → d.Coprime k ! →
      (∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
        (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
        Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}) →
      ∀ M N : ℕ, ∃ n ≥ N, (k !) ^ k ∣ n ∧ (∀ j ∈ Finset.Ico 1 k, (n / j + 1).Prime) ∧
        ∃ u : ℕ, n / k + 1 = d * u ∧ u.Coprime (d * M !)) := rfl

private abbrev PrimeTuples (s : ℕ) : Prop :=
  ∀ (a : Fin s → ℕ+) (b : Fin s → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}

example {k : ℕ} (hk : 2 ≤ k) (hp : PrimeTuples (k - 1)) (M N : ℕ) :
    ∃ n ≥ N, (k !) ^ k ∣ n ∧ (∀ j ∈ Finset.Ico 1 k, (n / j + 1).Prime) ∧
      (n / k + 1).Coprime M ! := by
  simpa only [one_mul, exists_eq_left'] using
    stirling_pattern_with_prescribed_factor hk (d := 1) le_rfl (Nat.coprime_one_left _) hp M N

example (hp : PrimeTuples 2) (M N : ℕ) :
    ∃ n ≥ N, (3 !) ^ 3 ∣ n ∧ (∀ j ∈ Finset.Ico 1 3, (n / j + 1).Prime) ∧
      ∃ u : ℕ, n / 3 + 1 = 25 * u ∧ u.Coprime (25 * M !) :=
  stirling_pattern_with_prescribed_factor (by decide) (by decide) (by decide) hp M N

/-- A prime factor with the roughness cutoff equal to that prime. -/
example : (3 !) ^ 3 ∣ 9720 ∧ (∀ j ∈ Finset.Ico 1 3, (9720 / j + 1).Prime) ∧
    9720 / 3 + 1 = 7 * 463 ∧ Nat.Coprime 463 (7 * 7 !) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro j hj
  obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ico.mp hj
  interval_cases j <;> norm_num

/-- The prescribed factor and its quotient can both have two distinct prime divisors. -/
example : (3 !) ^ 3 ∣ 1492992 ∧ (∀ j ∈ Finset.Ico 1 3, (1492992 / j + 1).Prime) ∧
    1492992 / 3 + 1 = 35 * (59 * 241) ∧ Nat.Coprime (59 * 241) (35 * 40 !) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro j hj
  obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ico.mp hj
  interval_cases j <;> norm_num

#print axioms ErdosSwarm.Erdos252.prime_tuple_pattern_on_progression
#print axioms ErdosSwarm.Erdos252.stirling_pattern_with_prescribed_factor
