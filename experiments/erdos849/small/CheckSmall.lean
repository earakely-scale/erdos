import ErdosSwarm

/-! # Checking Erdős Problem 849 for `t ≤ 4`

`ErdosSwarm.Erdos849Small` proves FC's `Erdos849.erdos_849` (FC `849.lean`, line 33,
`research open`) for `t ≤ 4` only: a partial result. This fixture writes FC's statement token for
token with `t ≤ 4` added, restates the four solution sets, checks the binomial identities behind
them, and pins the axioms. -/

open Nat

namespace Erdos849

/-- FC's `erdos_849`, token for token, with `t ≤ 4` added. -/
example :
    ∀ t ≥ 1, t ≤ 4 → ∃ a : ℕ,
      {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard = t :=
  ErdosSwarm.Erdos849Small.erdos_849_of_le_four

end Erdos849

namespace ErdosSwarm.Erdos849Small

/- ## The four solution sets -/

example : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 2} = {2} := sols_two
example : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 6} = {4, 6} := sols_six
example : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 120} = {10, 16, 120} := sols_120
example : {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = 3003} = {14, 15, 78, 3003} := sols_3003

/- ## The binomial identities behind them -/

example : choose 4 2 = 6 := by decide
example : choose 10 3 = 120 ∧ choose 16 2 = 120 := by decide
example : choose 14 6 = 3003 ∧ choose 15 5 = 3003 ∧ choose 78 2 = 3003 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [choose_eq_descFactorial_div_factorial] <;> decide

/-- The `n`-bound used for `a = 3003`: `3003 < choose 79 2 = 3081`. -/
example : choose 79 2 = 3081 := by decide

end ErdosSwarm.Erdos849Small

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos849Small.erdos_849_of_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos849Small.erdos_849_of_le_four

/--
info: 'ErdosSwarm.Erdos849Small.sols_3003' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos849Small.sols_3003
