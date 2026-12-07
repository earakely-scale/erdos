import ErdosSwarm

/-! Signed combinations of the divisor-count and divisor-sum factorial series. -/

open ErdosSwarm.Erdos252
open _root_.Erdos252 (erdos_252_sum)

example : type_of% @irrational_zero_one_combination =
    (∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      Irrational ((a : ℝ) * erdos_252_sum 0 + (b : ℝ) * erdos_252_sum 1)) := rfl

example : Irrational (erdos_252_sum 1 - erdos_252_sum 0) := by
  simpa [sub_eq_add_neg, add_comm] using irrational_zero_one_combination (-1) 1 (by decide)

example : Irrational (erdos_252_sum 0 - 2 * erdos_252_sum 1) := by
  simpa [sub_eq_add_neg] using irrational_zero_one_combination 1 (-2) (by decide)

example (a : ℤ) (ha : a ≠ 0) : Irrational ((a : ℝ) * erdos_252_sum 0) := by
  simpa using irrational_zero_one_combination a 0 (Or.inl ha)

example (b : ℤ) (hb : b ≠ 0) : Irrational ((b : ℝ) * erdos_252_sum 1) := by
  simpa using irrational_zero_one_combination 0 b (Or.inr hb)

/-- Clearing denominators converts rational linear independence into the signed-pair statement. -/
example : LinearIndependent ℚ ![(1 : ℝ), erdos_252_sum 0, erdos_252_sum 1] := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro c hc i
  have h : (c 0 : ℝ) + (c 1 : ℝ) * erdos_252_sum 0 + (c 2 : ℝ) * erdos_252_sum 1 = 0 := by
    simpa [Fin.sum_univ_three, zsmul_eq_mul] using hc
  have hc12 : c 1 = 0 ∧ c 2 = 0 := by
    by_contra hn
    apply (irrational_zero_one_combination (c 1) (c 2) (not_and_or.mp hn)).ne_int (-(c 0))
    push_cast
    linarith
  have hc0 : c 0 = 0 := by simpa [hc12.1, hc12.2] using h
  fin_cases i
  · exact hc0
  · exact hc12.1
  · exact hc12.2

#print axioms ErdosSwarm.Erdos252.irrational_zero_one_combination
