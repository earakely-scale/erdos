import ErdosSwarm

/-! Integer combinations of the divisor-power factorial series in Erdős #252. -/

open ErdosSwarm.Erdos252
open scoped Nat ArithmeticFunction.sigma

/-- Write `S r` for the series of exponent `r`. -/
private noncomputable abbrev S (r : ℕ) : ℝ := _root_.Erdos252.erdos_252_sum r

/-- The verbatim Formal Conjectures prime-tuples hypothesis for `m` linear forms. -/
private def Tuples (m : ℕ) : Prop :=
  ∀ (a : Fin m → ℕ+) (b : Fin m → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}

/-- The limiting exponent-`k` tail `C(k) + A(d)` at a prescribed factor `d`. -/
private def Limit (k : ℕ) (A : ℕ → ℝ) : Prop :=
  ∀ d ≥ 1, d.Coprime k ! → ∀ ε > (0 : ℝ), ∃ M N : ℕ, 0 < M ∧ 0 < N ∧
    ∀ n u, N ≤ n → (k !) ^ k ∣ n → (∀ j ∈ Finset.Ico 1 k, (n / j + 1).Prime) →
      n / k + 1 = d * u → u.Coprime (d * M !) → ∃ z : ℤ,
        |(∑' i, sigmaTailTerm k (n + 1) i) - z - sigmaStirlingConstant k - A d| < ε

/-- The shape of the shift: zero at `1`, `σₖ(k)/(kᵏ dᵏ)` at primes `d > k`. -/
private def Shift (k : ℕ) (A : ℕ → ℝ) : Prop :=
  A 1 = 0 ∧ ∀ d : ℕ, d.Prime → k < d → A d = (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k)

-- The final statement under the verbatim tuple hypothesis on `Fin (k - 1)`, for a general
-- integer-valued `c`; no irrationality or independence hypothesis.

example : type_of% @irrational_combination_of_pred_prime_tuples =
    ∀ {k : ℕ}, 2 ≤ k → Tuples (k - 1) → ∀ (c : ℕ → ℤ), c k ≠ 0 →
      Irrational (∑ r ∈ Finset.Icc 2 k, (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) := rfl

/-- The same with the hypothesis written out literally. -/
example {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime})
    (c : ℕ → ℤ) (hc : c k ≠ 0) :
    Irrational (∑ r ∈ Finset.Icc 2 k, (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  irrational_combination_of_pred_prime_tuples hk hp c hc

/-- The mixed-sign combination `S₃ - S₂` under two-form tuples. -/
example (h : Tuples 2) : Irrational (S 3 - S 2) := by
  have := irrational_combination_of_pred_prime_tuples (k := 3) (by decide) h
    (fun r => if r = 3 then 1 else if r = 2 then -1 else 0) (by decide)
  rw [show Finset.Icc 2 3 = {2, 3} by rfl] at this
  simpa [S, sub_eq_neg_add] using this

/-- `k = 2` under one-form tuples: `S₂` itself. -/
example (h : Tuples 1) : Irrational (S 2) := by
  have := irrational_combination_of_pred_prime_tuples (k := 2) le_rfl h (fun _ => 1) (by decide)
  rw [show Finset.Icc 2 2 = {2} by rfl] at this
  simpa [S] using this

/-- `k = 2` with a negative leading coefficient, under one-form tuples: `-2 S₂`. -/
example (h : Tuples 1) : Irrational (-2 * S 2) := by
  have := irrational_combination_of_pred_prime_tuples (k := 2) le_rfl h (fun _ => -2) (by decide)
  rw [show Finset.Icc 2 2 = {2} by rfl] at this
  simpa [S] using this

/-- A negative leading coefficient with mixed signs below: `-3 S₄ + 5 S₃ - S₂`. -/
example (h : Tuples 3) : Irrational (-3 * S 4 + 5 * S 3 - S 2) := by
  have := irrational_combination_of_pred_prime_tuples (k := 4) (by decide) h
    (fun r => if r = 4 then -3 else if r = 3 then 5 else if r = 2 then -1 else 0) (by decide)
  rw [show Finset.Icc 2 4 = {2, 3, 4} by rfl] at this
  convert this using 1
  simp [S]
  ring

-- The conditional forms the final theorem is assembled from.

example : type_of% @irrational_combination_of_pred_prime_tuples_of_limit =
    ∀ {k : ℕ}, 2 ≤ k → Tuples (k - 1) → ∀ (c : ℕ → ℤ), c k ≠ 0 → ∀ (A : ℕ → ℝ), A 1 = 0 →
      (∀ d : ℕ, d.Prime → k < d → A d = (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k)) →
      Limit k A →
      Irrational (∑ r ∈ Finset.Icc 2 k, (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) := rfl

/-- Step 2's shift and limit satisfy the shape the conditional form asks for. -/
example {k : ℕ} (hk : 2 ≤ k) : Shift k (lastCofactorShift k) ∧ Limit k (lastCofactorShift k) :=
  ⟨⟨lastCofactorShift_one k, fun _ hd _ => lastCofactorShift_prime hd⟩,
    fun d _ _ _ hε => sigma_tail_near_stirling_add_shift hk d hε⟩

/-- Eventual integrality over any finite set of exponents. -/
example (s : Finset ℕ) (c : ℕ → ℤ) (q : ℚ)
    (hq : (q : ℝ) = ∑ r ∈ s, (c r : ℝ) * S r) :
    ∀ n ≥ q.den, ∃ Z : ℤ, ∑ r ∈ s, (c r : ℝ) * ∑' j, sigmaTailTerm r (n + 1) j = Z :=
  sum_tails_isInt_of_eq_rat s c hq

/-- `n! · S_r` is an integer plus the scaled tail. -/
example (r n : ℕ) : ∃ A : ℤ, (n ! : ℝ) * S r = A + ∑' j, sigmaTailTerm r (n + 1) j :=
  factorial_mul_sum_eq_int_add_tail r n

#print axioms ErdosSwarm.Erdos252.irrational_combination_of_pred_prime_tuples
#print axioms ErdosSwarm.Erdos252.irrational_combination_of_pred_prime_tuples_of_limit
#print axioms ErdosSwarm.Erdos252.irrational_combination_of_pattern_and_limit
#print axioms ErdosSwarm.Erdos252.irrational_combination_of_tail_limits
#print axioms ErdosSwarm.Erdos252.sum_tails_isInt_of_eq_rat
