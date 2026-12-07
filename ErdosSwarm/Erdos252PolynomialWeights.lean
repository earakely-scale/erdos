import ErdosSwarm.Erdos252LowTriple

/-!
# Polynomial weights on divisors

For an integer polynomial `P`, put `W(P) = ∑ₙ (∑_{d ∣ n} P(d)) / n!`. Writing
`P(d) = ∑ᵣ cᵣ dʳ` turns the divisor sum into `∑ᵣ cᵣ σᵣ(n)`, so `W(P)` is the finite
combination `∑_{r ≤ deg P} cᵣ Sᵣ` of the divisor series `Sᵣ = ∑ₙ σᵣ(n) / n!`. The
accepted signed-combination theorems then apply at the leading coefficient:

* `natDegree P ≤ 1`: `irrational_zero_one_combination`, with no hypothesis;
* `natDegree P = 2`: `irrational_range_combination_two`, with no hypothesis;
* `natDegree P = k ≥ 2`: `irrational_range_combination_of_pred_prime_tuples`, assuming the
  Formal Conjectures prime-tuples hypothesis for `k - 1` linear forms.

The polynomial may take negative values, so this covers many signed divisor sums.
-/

namespace ErdosSwarm.Erdos252

open Finset Polynomial
open scoped Nat ArithmeticFunction.sigma
open _root_.Erdos252 (erdos_252_sum)

/-- The factorial series weighted by the divisor sums of an integer polynomial. -/
noncomputable def polyWeightSum (P : ℤ[X]) : ℝ :=
  ∑' n : ℕ, ((∑ d ∈ n.divisors, P.eval (d : ℤ) : ℤ) : ℝ) / (n ! : ℝ)

/-- The divisor sum of `P` is the combination of `σᵣ` with the coefficients of `P`. -/
theorem cast_sum_divisors_eval (P : ℤ[X]) (n : ℕ) :
    ((∑ d ∈ n.divisors, P.eval (d : ℤ) : ℤ) : ℝ) =
      ∑ r ∈ range (P.natDegree + 1), (P.coeff r : ℝ) * (σ r n : ℝ) := by
  simp_rw [eval_eq_sum_range, ArithmeticFunction.sigma_apply]
  push_cast
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm

/-- Each term of `W(P)` is the combination of the terms of the `Sᵣ`. -/
theorem polyWeight_term_eq (P : ℤ[X]) (n : ℕ) :
    ((∑ d ∈ n.divisors, P.eval (d : ℤ) : ℤ) : ℝ) / (n ! : ℝ) =
      ∑ r ∈ range (P.natDegree + 1), (P.coeff r : ℝ) * ((σ r n : ℝ) / (n ! : ℝ)) := by
  rw [cast_sum_divisors_eval, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => mul_div_assoc _ _ _

/-- The real terms of `W(P)` are summable. -/
theorem summable_polyWeight (P : ℤ[X]) :
    Summable (fun n : ℕ => ((∑ d ∈ n.divisors, P.eval (d : ℤ) : ℤ) : ℝ) / (n ! : ℝ)) := by
  simp_rw [polyWeight_term_eq]
  exact summable_sum fun r _ => (summable_sigma_div_factorial r).mul_left _

/-- The series `W(P)` converges absolutely. -/
theorem summable_abs_polyWeight (P : ℤ[X]) :
    Summable (fun n : ℕ => |((∑ d ∈ n.divisors, P.eval (d : ℤ) : ℤ) : ℝ) / (n ! : ℝ)|) :=
  (summable_polyWeight P).abs

/-- **Expansion.** `W(P) = ∑_{r ≤ deg P} P.coeff r * Sᵣ`, also for `P = 0`. -/
theorem polyWeightSum_eq (P : ℤ[X]) :
    polyWeightSum P =
      ∑ r ∈ range (P.natDegree + 1), (P.coeff r : ℝ) * erdos_252_sum r := by
  unfold polyWeightSum
  simp_rw [polyWeight_term_eq]
  rw [Summable.tsum_finsetSum fun r _ => (summable_sigma_div_factorial r).mul_left _]
  exact Finset.sum_congr rfl fun r _ => tsum_mul_left

/-- The expansion over any longer range `r ≤ N` with `deg P ≤ N`. -/
theorem polyWeightSum_eq_of_natDegree_le (P : ℤ[X]) {N : ℕ} (hN : P.natDegree ≤ N) :
    polyWeightSum P = ∑ r ∈ range (N + 1), (P.coeff r : ℝ) * erdos_252_sum r := by
  rw [polyWeightSum_eq]
  refine Finset.sum_subset (range_subset_range.2 (by omega)) fun r _ hr => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hr), Int.cast_zero, zero_mul]

@[simp] theorem polyWeightSum_zero : polyWeightSum 0 = 0 := by
  simp [polyWeightSum]

/-- The monomial `Xʳ` gives back the divisor series `Sᵣ`. -/
theorem polyWeightSum_X_pow (r : ℕ) : polyWeightSum (X ^ r) = erdos_252_sum r := by
  rw [polyWeightSum_eq, natDegree_X_pow, Finset.sum_eq_single_of_mem r (self_mem_range_succ r)]
  · simp
  · intro s _ hs
    simp [coeff_X_pow, hs]

/-- Degree at most one: no hypothesis is needed. -/
theorem irrational_polyWeightSum_of_natDegree_le_one {P : ℤ[X]} (hP : P ≠ 0)
    (hd : P.natDegree ≤ 1) : Irrational (polyWeightSum P) := by
  rw [polyWeightSum_eq_of_natDegree_le P hd]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  have hlead : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hP
  refine irrational_zero_one_combination _ _ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h | h <;> rw [h] at hlead
  · exact Or.inl hlead
  · exact Or.inr hlead

/-- Degree two: no hypothesis is needed (Dirichlet's theorem supplies the one form). -/
theorem irrational_polyWeightSum_of_natDegree_eq_two {P : ℤ[X]} (hd : P.natDegree = 2) :
    Irrational (polyWeightSum P) := by
  have hP : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hlead : P.coeff 2 ≠ 0 := hd ▸ leadingCoeff_ne_zero.2 hP
  rw [polyWeightSum_eq, hd]
  exact irrational_range_combination_two (fun r => P.coeff r) hlead

/-- **Unconditional through degree two.** -/
theorem irrational_polyWeightSum_of_natDegree_le_two {P : ℤ[X]} (hP : P ≠ 0)
    (hd : P.natDegree ≤ 2) : Irrational (polyWeightSum P) := by
  rcases Nat.lt_or_ge P.natDegree 2 with h | h
  · exact irrational_polyWeightSum_of_natDegree_le_one hP (by omega)
  · exact irrational_polyWeightSum_of_natDegree_eq_two (by omega)

/-- **Polynomial weights under prime `(deg P - 1)`-tuples.** For a nonzero integer
polynomial `P`, assume the Formal Conjectures prime-tuples hypothesis for `deg P - 1` linear
forms. Then `∑ₙ (∑_{d ∣ n} P(d)) / n!` is irrational. -/
theorem irrational_polyWeightSum_of_prime_tuples {P : ℤ[X]} (hP : P ≠ 0)
    (hp : ∀ (a : Fin (P.natDegree - 1) → ℕ+) (b : Fin (P.natDegree - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}) :
    Irrational (polyWeightSum P) := by
  rcases Nat.lt_or_ge P.natDegree 2 with h | h
  · exact irrational_polyWeightSum_of_natDegree_le_one hP (by omega)
  · rw [polyWeightSum_eq]
    exact irrational_range_combination_of_pred_prime_tuples h hp (fun r => P.coeff r)
      (leadingCoeff_ne_zero.2 hP)

/-- The same with the degree named: `deg P = k` and the hypothesis on `Fin (k - 1)`. -/
theorem irrational_polyWeightSum_of_prime_tuples_of_natDegree_eq {P : ℤ[X]} {k : ℕ}
    (hk : P.natDegree = k) (hP : P ≠ 0)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}) :
    Irrational (polyWeightSum P) := by
  subst hk
  exact irrational_polyWeightSum_of_prime_tuples hP hp

end ErdosSwarm.Erdos252
