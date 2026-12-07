import ErdosSwarm

/-! Unconditional irrationality of nonzero integer combinations of `S₀`, `S₁`, `S₂`
(Erdős #252), and the general signed theorem over `range (k + 1)` that it uses. -/

open ErdosSwarm.Erdos252

/-- Write `S r` for the series of exponent `r`. -/
private noncomputable abbrev S (r : ℕ) : ℝ := _root_.Erdos252.erdos_252_sum r

/-- The verbatim Formal Conjectures prime-tuples hypothesis for `m` linear forms. -/
private def Tuples (m : ℕ) : Prop :=
  ∀ (a : Fin m → ℕ+) (b : Fin m → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}

-- The general theorem: the sum runs over `range (k + 1)`, so exponents `r = 0` and `r = 1`
-- are included. Arbitrary signed integer coefficients; hypotheses `2 ≤ k`, `c k ≠ 0` and
-- the tuple hypothesis on `Fin (k - 1)`.

example : type_of% @irrational_range_combination_of_pred_prime_tuples =
    ∀ {k : ℕ}, 2 ≤ k → Tuples (k - 1) → ∀ (c : ℕ → ℤ), c k ≠ 0 →
      Irrational (∑ r ∈ Finset.range (k + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  rfl

/-- The general theorem with the hypothesis written out literally. -/
example {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime})
    (c : ℕ → ℤ) (hc : c k ≠ 0) :
    Irrational (∑ r ∈ Finset.range (k + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  irrational_range_combination_of_pred_prime_tuples hk hp c hc

/-- The `r = 0` and `r = 1` terms are really in the sum. -/
example (k : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (k + 2), f r = f 0 + f 1 + ∑ r ∈ Finset.Ico 2 (k + 2), f r := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) (by omega),
    Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
  simp

-- At `k = 2` the tuple hypothesis is Dirichlet's theorem, so the range form is unconditional.

example : Tuples (2 - 1) := pred_prime_tuples_two

example : type_of% @irrational_range_combination_two =
    ∀ (c : ℕ → ℤ), c 2 ≠ 0 →
      Irrational (∑ r ∈ Finset.range (2 + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  rfl

example (c : ℕ → ℤ) (hc : c 2 ≠ 0) :
    Irrational (∑ r ∈ Finset.range (2 + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  irrational_range_combination_of_pred_prime_tuples le_rfl pred_prime_tuples_two c hc

-- The unconditional nonzero-triple theorem.

example : type_of% @irrational_zero_one_two_combination =
    ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      Irrational ((a : ℝ) * _root_.Erdos252.erdos_252_sum 0 +
        (b : ℝ) * _root_.Erdos252.erdos_252_sum 1 + (c : ℝ) * _root_.Erdos252.erdos_252_sum 2) :=
  rfl

/-- `S₂ - S₁ + 2 S₀` (branch `c ≠ 0`). -/
example : Irrational (S 2 - S 1 + 2 * S 0) := by
  have := irrational_zero_one_two_combination 2 (-1) 1 (by decide)
  convert this using 1
  push_cast
  ring

/-- A negative leading coefficient: `-3 S₂ + 5 S₁ - S₀` (branch `c ≠ 0`). -/
example : Irrational (-3 * S 2 + 5 * S 1 - S 0) := by
  have := irrational_zero_one_two_combination (-1) 5 (-3) (by decide)
  convert this using 1
  push_cast
  ring

/-- A negative leading coefficient and a vanishing low term: `-S₂ + 4 S₀`. -/
example : Irrational (-S 2 + 4 * S 0) := by
  have := irrational_zero_one_two_combination 4 0 (-1) (by decide)
  convert this using 1
  push_cast
  ring

/-- `S₂` alone (both low coefficients vanish). -/
example : Irrational (S 2) := by
  simpa using irrational_zero_one_two_combination 0 0 1 (by decide)

/-- A vanishing top coefficient: `S₁ - S₀` (branch `c = 0`). -/
example : Irrational (S 1 - S 0) := by
  have := irrational_zero_one_two_combination (-1) 1 0 (by decide)
  convert this using 1
  push_cast
  ring

/-- A vanishing top coefficient with a negative leading term: `-2 S₁ + 7 S₀` (branch `c = 0`). -/
example : Irrational (-2 * S 1 + 7 * S 0) := by
  have := irrational_zero_one_two_combination 7 (-2) 0 (by decide)
  convert this using 1
  push_cast
  ring

/-- Only `S₀`: `-5 S₀` (branch `c = 0`, `b = 0`). -/
example : Irrational (-5 * S 0) := by
  simpa using irrational_zero_one_two_combination (-5) 0 0 (by decide)

-- Clearing denominators: `1, S₀, S₁, S₂` are linearly independent over `ℚ`.

example : LinearIndependent ℚ ![(1 : ℝ), S 0, S 1, S 2] :=
  linearIndependent_one_zero_one_two

/-- Rational coefficients: `q₀ + q₁ S₀ + q₂ S₁ + q₃ S₂ = 0` forces all `qᵢ = 0`. -/
example (q : Fin 4 → ℚ)
    (h : (q 0 : ℝ) + (q 1 : ℝ) * S 0 + (q 2 : ℝ) * S 1 + (q 3 : ℝ) * S 2 = 0) : q = 0 := by
  have := Fintype.linearIndependent_iff.mp linearIndependent_one_zero_one_two q
    (by simpa [Fin.sum_univ_four, Algebra.smul_def] using h)
  exact funext this

#print axioms ErdosSwarm.Erdos252.irrational_range_combination_two
#print axioms ErdosSwarm.Erdos252.irrational_zero_one_two_combination
#print axioms ErdosSwarm.Erdos252.linearIndependent_one_zero_one_two
