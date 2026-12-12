import ErdosSwarm

/-! Check the #148 exponential lower bound `4 F k ≤ F (k + 1)` against FC's literal solution set. -/

open ErdosSwarm.Erdos148

/-- The largest element of a representation of `1` by at least two unit fractions is not a prime
power. -/
example (S : Finset ℕ) (hS : 2 ≤ S.card) (h0 : 0 ∉ S) (hsum : ∑ n ∈ S, (1 : ℚ) / n = 1) :
    ¬ IsPrimePow (S.sup id) :=
  not_isPrimePow_sup hS h0 hsum

example (k : ℕ) :
    ∑ S ∈ (solutionSet_finite k).toFinset, (((S.sup id) ^ 2).divisors.filter (· < S.sup id)).card ≤
      {S : Finset ℕ | S.card = k + 1 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard :=
  sum_card_splitDivisors_le k

example (k : ℕ) (hk : 2 ≤ k) :
    4 * {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard ≤
      {S : Finset ℕ | S.card = k + 1 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard :=
  four_mul_F_le k hk

example (k : ℕ) (hk : 3 ≤ k) :
    4 ^ (k - 3) ≤ {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard :=
  four_pow_le_F k hk

/-- For `{2, 3, 6}` the admissible divisors of `36` below `6` are `1, 2, 3, 4`. The four splits
are four of the six representations counted by `F 4 = 6`. -/
example : splitDivisors {2, 3, 6} = {1, 2, 3, 4} := by decide +kernel
example : splitDiv {2, 3, 6} 1 = {2, 3, 7, 42} := by decide
example : splitDiv {2, 3, 6} 2 = {2, 3, 8, 24} := by decide
example : splitDiv {2, 3, 6} 3 = {2, 3, 9, 18} := by decide
example : splitDiv {2, 3, 6} 4 = {2, 3, 10, 15} := by decide

/-- Consistent with the exact values `F 3 = 1`, `F 4 = 6`, `F 5 = 72`, `F 6 = 2320`. -/
example : 4 * Erdos148.F 3 ≤ Erdos148.F 4 ∧ 4 * Erdos148.F 4 ≤ Erdos148.F 5 ∧
    4 * Erdos148.F 5 ≤ Erdos148.F 6 := by
  rw [Erdos148.F_three, F_four, F_five, F_six]; decide

/-- A new lower bound for `F 7` (FC's `F_first_values` states `F 7 = 245765`). -/
example : 9280 ≤ Erdos148.F 7 := by
  have := four_mul_F_le 6 (by norm_num)
  rw [F_six] at this
  omega

example : ∀ r : ℕ, 4 ^ r * 2320 ≤ Erdos148.F (6 + r) := by
  intro r
  simpa only [F_six] using four_pow_mul_F_le 6 r (by decide)

example : 37120 ≤ Erdos148.F 8 := by
  have h := four_pow_mul_F_le 6 2 (by decide)
  norm_num [F_six] at h
  exact h

/-- info: 'ErdosSwarm.Erdos148.not_isPrimePow_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_isPrimePow_sup

/-- info: 'ErdosSwarm.Erdos148.sum_card_splitDivisors_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_card_splitDivisors_le

/-- info: 'ErdosSwarm.Erdos148.four_mul_F_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_mul_F_le

/-- info: 'ErdosSwarm.Erdos148.four_pow_mul_F_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_pow_mul_F_le

/-- info: 'ErdosSwarm.Erdos148.four_pow_le_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_pow_le_F
