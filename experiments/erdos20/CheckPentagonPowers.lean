import ErdosSwarm

/-! Root-import tests for the iterated pentagon lower bounds. -/

open ErdosSwarm.Erdos20
open _root_.Erdos20 (f)
open scoped ENNReal

example (j : ℕ) : ∃ a : ℕ, a ^ 2 * 10 = 10 ^ (3 ^ j : ℕ) ∧ HasBlock (3 ^ j) a :=
  exists_pentagon_block j

example (j : ℕ) : 10 ^ (((3 : ℕ) ^ j - 1) / 2) < f (3 ^ j) 3 :=
  pentagon_pow_lt_f j

example : 1 < f 1 3 := pentagon_pow_lt_f 0
example : 10000 < f 9 3 := pentagon_pow_lt_f 2

example : (10 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ growthRate 3 := sqrt_ten_le_growthRate_three

#print axioms pentagon_block
#print axioms pentagon_iteration
#print axioms exists_pentagon_block
#print axioms pentagon_pow_lt_f
#print axioms sqrt_ten_le_growthRate_three
