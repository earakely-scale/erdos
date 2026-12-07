import ErdosSwarm

/-! Integer combinations of the divisor-power series from exponent zero in Erdős #252. -/

open ErdosSwarm.Erdos252
open scoped Nat ArithmeticFunction.sigma

/-- Write `S r` for the series of exponent `r`. -/
private noncomputable abbrev S (r : ℕ) : ℝ := _root_.Erdos252.erdos_252_sum r

/-- The verbatim Formal Conjectures prime-tuples hypothesis for `m` linear forms. -/
private def Tuples (m : ℕ) : Prop :=
  ∀ (a : Fin m → ℕ+) (b : Fin m → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}

-- The final statement: the sum runs over `range (k + 1)`, so it includes exponents `0`
-- and `1`; general integer-valued `c`, only `2 ≤ k`, `c k ≠ 0` and the tuple hypothesis.

example : type_of% @irrational_range_combination_of_pred_prime_tuples =
    ∀ {k : ℕ}, 2 ≤ k → Tuples (k - 1) → ∀ (c : ℕ → ℤ), c k ≠ 0 →
      Irrational (∑ r ∈ Finset.range (k + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  rfl

/-- The same with the hypothesis written out literally. -/
example {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime})
    (c : ℕ → ℤ) (hc : c k ≠ 0) :
    Irrational (∑ r ∈ Finset.range (k + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  irrational_range_combination_of_pred_prime_tuples hk hp c hc

/-- Mixed signs with nonzero low exponents at `k = 2`: `S₂ - S₁ + 2 S₀` (one-form tuples). -/
example (h : Tuples 1) : Irrational (S 2 - S 1 + 2 * S 0) := by
  have := irrational_range_combination_of_pred_prime_tuples (k := 2) le_rfl h
    (fun r => if r = 2 then 1 else if r = 1 then -1 else if r = 0 then 2 else 0) (by decide)
  convert this using 1
  simp [S, Finset.sum_range_succ]
  ring

/-- Mixed signs at `k = 3`: `S₃ - S₂ + 4 S₁ - 7 S₀` (two-form tuples). -/
example (h : Tuples 2) : Irrational (S 3 - S 2 + 4 * S 1 - 7 * S 0) := by
  have := irrational_range_combination_of_pred_prime_tuples (k := 3) (by decide) h
    (fun r => if r = 3 then 1 else if r = 2 then -1 else if r = 1 then 4 else
      if r = 0 then -7 else 0) (by decide)
  convert this using 1
  simp [S, Finset.sum_range_succ]
  ring

/-- A negative leading coefficient at `k = 2`: `-S₂ + S₁ - S₀` (one-form tuples). -/
example (h : Tuples 1) : Irrational (-S 2 + S 1 - S 0) := by
  have := irrational_range_combination_of_pred_prime_tuples (k := 2) le_rfl h
    (fun r => if r = 2 then -1 else if r = 1 then 1 else if r = 0 then -1 else 0) (by decide)
  convert this using 1
  simp [S, Finset.sum_range_succ]
  ring

/-- A negative leading coefficient with a vanishing middle term at `k = 3`:
`-2 S₃ + 5 S₀` (two-form tuples). -/
example (h : Tuples 2) : Irrational (-2 * S 3 + 5 * S 0) := by
  have := irrational_range_combination_of_pred_prime_tuples (k := 3) (by decide) h
    (fun r => if r = 3 then -2 else if r = 0 then 5 else 0) (by decide)
  convert this using 1
  simp [S, Finset.sum_range_succ]
  ring

/-- Only exponents `1` and `4`: `-3 S₄ + S₁` (three-form tuples). -/
example (h : Tuples 3) : Irrational (-3 * S 4 + S 1) := by
  have := irrational_range_combination_of_pred_prime_tuples (k := 4) (by decide) h
    (fun r => if r = 4 then -3 else if r = 1 then 1 else 0) (by decide)
  convert this using 1
  simp [S, Finset.sum_range_succ]
  ring

-- The conditional core has exactly the hypotheses of the `Icc 2 k` core.

example : type_of% @irrational_range_combination_of_tail_limits =
    ∀ {k : ℕ}, 2 ≤ k → ∀ (c : ℕ → ℤ), c k ≠ 0 → ∀ (A : ℕ → ℝ), A 1 = 0 →
      (∀ d : ℕ, d.Prime → k < d → A d = (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k)) →
      (∀ d ≥ 1, d.Coprime k ! → ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N,
        (k !) ^ k ∣ n ∧ (∀ j ∈ Finset.Ico 1 k, (n / j + 1).Prime) ∧ ∃ z : ℤ,
          |(∑' i, sigmaTailTerm k (n + 1) i) - z - sigmaStirlingConstant k - A d| < ε) →
      Irrational (∑ r ∈ Finset.range (k + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  rfl

/-- At a prime cutoff the tails of exponents `0` and `1` are eventually near integers. -/
example {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, (n + 1).Prime → ∀ r ∈ Finset.range 2,
    ∃ z : ℤ, |(∑' j, sigmaTailTerm r (n + 1) j) - z| < ε :=
  low_tails_near_int_of_prime hε

#print axioms ErdosSwarm.Erdos252.irrational_range_combination_of_pred_prime_tuples
#print axioms ErdosSwarm.Erdos252.irrational_range_combination_of_tail_limits
#print axioms ErdosSwarm.Erdos252.low_tails_near_int_of_prime
