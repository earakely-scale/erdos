import ErdosSwarm

/-! Polynomial weights on divisors (Erdős #252): `W(P) = ∑ₙ (∑_{d ∣ n} P(d)) / n!` is the
combination `∑_{r ≤ deg P} P.coeff r * Sᵣ`, irrational for `P ≠ 0` under prime
`(deg P - 1)`-tuples, and unconditionally through degree two. -/

open ErdosSwarm.Erdos252 Polynomial
open scoped Nat

/-- Write `S r` for the series of exponent `r`. -/
private noncomputable abbrev S (r : ℕ) : ℝ := _root_.Erdos252.erdos_252_sum r

/-- The prime-tuples hypothesis for `m` linear forms, as the theorems state it. -/
private def Tuples (m : ℕ) : Prop :=
  ∀ (a : Fin m → ℕ+) (b : Fin m → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}

/-- The hypothesis exactly as Formal Conjectures writes it (`erdos_252.variants.prime_tuples`,
with `Fin k` replaced by `Fin m`) is the same proposition. -/
example (m : ℕ) : (∀ (a : Fin m → ℕ+) (b : Fin m → ℕ)
    (_hab : ∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)),
    Set.Infinite {n | ∀ i : Fin m, (a i * n + b i).Prime}) = Tuples m := rfl

-- The definition, unfolded.
example (P : ℤ[X]) : polyWeightSum P =
    ∑' n : ℕ, ((∑ d ∈ n.divisors, P.eval (d : ℤ) : ℤ) : ℝ) / (n ! : ℝ) := rfl

-- Summability, plain and absolute.
example (P : ℤ[X]) :
    Summable (fun n : ℕ => ((∑ d ∈ n.divisors, P.eval (d : ℤ) : ℤ) : ℝ) / (n ! : ℝ)) :=
  summable_polyWeight P
example (P : ℤ[X]) :
    Summable (fun n : ℕ => |((∑ d ∈ n.divisors, P.eval (d : ℤ) : ℤ) : ℝ) / (n ! : ℝ)|) :=
  summable_abs_polyWeight P

-- The expansion, for every polynomial.
example (P : ℤ[X]) : polyWeightSum P =
    ∑ r ∈ Finset.range (P.natDegree + 1), (P.coeff r : ℝ) * S r := polyWeightSum_eq P

-- `W(0) = 0`, and `W(Xʳ) = Sᵣ` for every `r`, including `r = 0` (`X⁰ = 1`).
example : polyWeightSum 0 = 0 := polyWeightSum_zero
example (r : ℕ) : polyWeightSum (X ^ r) = S r := polyWeightSum_X_pow r
example : polyWeightSum 1 = S 0 := by simpa using polyWeightSum_X_pow 0
example : polyWeightSum X = S 1 := by simpa using polyWeightSum_X_pow 1

/-- The divisor sum is linear in `σ`: at `n = 6`, `∑_{d ∣ 6} (d² - 5) = 50 - 20 = 30`. -/
example : (∑ d ∈ (6 : ℕ).divisors, (X ^ 2 - C 5 : ℤ[X]).eval (d : ℤ)) = 30 := by
  rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
  simp

/-- `X² - 5` takes negative values: the `n = 1` divisor sum is `-4`. -/
example : (∑ d ∈ (1 : ℕ).divisors, (X ^ 2 - C 5 : ℤ[X]).eval (d : ℤ)) = -4 := by
  simp

-- Unconditional cases.

/-- A constant: `W(C c) = c S₀`, irrational for `c ≠ 0`. -/
example : Irrational (polyWeightSum (C 3)) :=
  irrational_polyWeightSum_of_natDegree_le_one (by simp) (by simp)

/-- A linear polynomial `5X - 2`. -/
example : Irrational (polyWeightSum (C 5 * X - C 2)) :=
  irrational_polyWeightSum_of_natDegree_le_one (by
    intro h; simpa using congrArg (fun P => P.coeff 1) h) (by compute_degree!)

/-- The mixed-sign quadratic `2X² - 3X + 1` has degree two and expands to
`S₀ - 3 S₁ + 2 S₂`. -/
private theorem quad_natDegree : (C 2 * X ^ 2 - C 3 * X + 1 : ℤ[X]).natDegree = 2 := by
  compute_degree!

example : polyWeightSum (C 2 * X ^ 2 - C 3 * X + 1) = S 0 - 3 * S 1 + 2 * S 2 := by
  rw [polyWeightSum_eq, quad_natDegree]
  simp [Finset.sum_range_succ, coeff_X, coeff_one]
  ring

/-- **Unconditional:** `∑ₙ (∑_{d ∣ n} (2d² - 3d + 1)) / n!` is irrational. -/
example : Irrational (polyWeightSum (C 2 * X ^ 2 - C 3 * X + 1)) :=
  irrational_polyWeightSum_of_natDegree_eq_two quad_natDegree

/-- **Unconditional:** `X² - 5`, negative at `d = 1, 2`. -/
example : Irrational (polyWeightSum (X ^ 2 - C 5)) :=
  irrational_polyWeightSum_of_natDegree_eq_two natDegree_X_pow_sub_C

/-- The general unconditional theorem has no prime hypothesis. -/
example : type_of% @irrational_polyWeightSum_of_natDegree_le_two =
    ∀ {P : ℤ[X]}, P ≠ 0 → P.natDegree ≤ 2 → Irrational (polyWeightSum P) := rfl

-- Conditional cases.

/-- The conditional theorem: the hypothesis has exactly `deg P - 1` forms. -/
example : type_of% @irrational_polyWeightSum_of_prime_tuples =
    ∀ {P : ℤ[X]}, P ≠ 0 → Tuples (P.natDegree - 1) → Irrational (polyWeightSum P) := rfl

/-- First conditional degree: `X³ - X` needs two forms. -/
example (hp : Tuples 2) : Irrational (polyWeightSum (X ^ 3 - X)) :=
  irrational_polyWeightSum_of_prime_tuples_of_natDegree_eq (k := 3) (by compute_degree!)
    (by intro h; simpa [coeff_X] using congrArg (fun P => P.coeff 3) h) hp

/-- A sparse higher-degree example: `X⁵ - 7` (coefficients of `X¹ … X⁴` vanish) needs four
forms. Its weight series is `S₅ - 7 S₀`. -/
example : polyWeightSum (X ^ 5 - C 7) = S 5 - 7 * S 0 := by
  rw [polyWeightSum_eq, natDegree_X_pow_sub_C]
  simp [Finset.sum_range_succ, coeff_X_pow]
  ring

example (hp : Tuples 4) : Irrational (polyWeightSum (X ^ 5 - C 7)) :=
  irrational_polyWeightSum_of_prime_tuples_of_natDegree_eq natDegree_X_pow_sub_C
    (X_pow_sub_C_ne_zero (by norm_num) 7) hp

#print axioms ErdosSwarm.Erdos252.polyWeightSum_eq
#print axioms ErdosSwarm.Erdos252.summable_abs_polyWeight
#print axioms ErdosSwarm.Erdos252.polyWeightSum_X_pow
#print axioms ErdosSwarm.Erdos252.irrational_polyWeightSum_of_natDegree_le_two
#print axioms ErdosSwarm.Erdos252.irrational_polyWeightSum_of_prime_tuples
#print axioms ErdosSwarm.Erdos252.irrational_polyWeightSum_of_prime_tuples_of_natDegree_eq
