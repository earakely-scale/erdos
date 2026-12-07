import ErdosSwarm.Erdos252LowPair
import ErdosSwarm.Erdos252OneFormDirichlet
import ErdosSwarm.Erdos252RangeCombination

/-!
# Irrational combinations of the first three divisor series

Write `Sᵣ` for the factorial series with numerator `σᵣ`. This file shows that every nonzero
integer combination `a S₀ + b S₁ + c S₂` is irrational, with no hypothesis. Equivalently,
`1, S₀, S₁, S₂` are linearly independent over `ℚ`.

* If `c ≠ 0`, take `k = 2` in `irrational_range_combination_of_pred_prime_tuples`. Its
  one-form prime-tuple hypothesis on `Fin (2 - 1)` is `pred_prime_tuples_two`, which is
  Dirichlet's theorem.
* If `c = 0`, this is `irrational_zero_one_combination`.
-/

namespace ErdosSwarm.Erdos252

open Finset
open _root_.Erdos252 (erdos_252_sum)

/-- At `k = 2` the signed combination over `range (k + 1)` needs no hypothesis, because
Dirichlet's theorem supplies the one-form prime-tuple hypothesis. -/
theorem irrational_range_combination_two (c : ℕ → ℤ) (hc : c 2 ≠ 0) :
    Irrational (∑ r ∈ range (2 + 1), (c r : ℝ) * erdos_252_sum r) :=
  irrational_range_combination_of_pred_prime_tuples le_rfl pred_prime_tuples_two c hc

/-- Every nonzero integer combination of `S₀`, `S₁` and `S₂` is irrational. -/
theorem irrational_zero_one_two_combination (a b c : ℤ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Irrational ((a : ℝ) * erdos_252_sum 0 + (b : ℝ) * erdos_252_sum 1 +
      (c : ℝ) * erdos_252_sum 2) := by
  by_cases hc : c = 0
  · subst c
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd rfl h
    simpa using irrational_zero_one_combination a b hab
  · let f : ℕ → ℤ := fun r => if r = 0 then a else if r = 1 then b else c
    have hf : f 2 ≠ 0 := by simpa [f] using hc
    simpa [f, sum_range_succ] using irrational_range_combination_two f hf

/-- Clearing denominators: `1, S₀, S₁, S₂` are linearly independent over `ℚ`. -/
theorem linearIndependent_one_zero_one_two :
    LinearIndependent ℚ
      ![(1 : ℝ), erdos_252_sum 0, erdos_252_sum 1, erdos_252_sum 2] := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro c hc i
  have h : (c 0 : ℝ) + (c 1 : ℝ) * erdos_252_sum 0 + (c 2 : ℝ) * erdos_252_sum 1 +
      (c 3 : ℝ) * erdos_252_sum 2 = 0 := by
    simpa [Fin.sum_univ_four, zsmul_eq_mul] using hc
  have hc123 : c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
    by_contra hn
    have hn' : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 := by tauto
    apply (irrational_zero_one_two_combination (c 1) (c 2) (c 3) hn').ne_int (-(c 0))
    push_cast
    linarith
  have hc0 : c 0 = 0 := by
    obtain ⟨h1, h2, h3⟩ := hc123
    exact_mod_cast (by simpa [h1, h2, h3] using h : (c 0 : ℝ) = 0)
  fin_cases i
  · exact hc0
  · exact hc123.1
  · exact hc123.2.1
  · exact hc123.2.2

end ErdosSwarm.Erdos252
