import ErdosSwarm

/-! Check brief B (`terminal_budget`) of the Erdős #530 marginal plan through the root. -/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap
open scoped Classical

-- The row constants and `outerCost`, moved from `Plan.lean` to `Row.lean`, keep their values.
example : kappa = 1024 / 10000 := rfl
example : eps = 1 / 10 ^ 8 := rfl
example (M : ℕ) : m M = Real.sqrt M := rfl
example (M : ℕ) : LargeHost M ↔ (2 : ℝ) ^ 512 ≤ m M := Iff.rfl
example (M : ℕ) : target M = seedSize M (1 - kappa) := rfl
example (M : ℕ) : outerCost M = m M ^ (7 / 8 : ℝ) * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) *
    Real.log (m M)) := rfl

-- The exact statement of `Plan.lean`'s brief B, closed by the root export.
example : ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 24 * m M →
    ∀ P ∈ Erdos530Gap93.leavesT C (Erdos530Gap93.Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
      ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
        ((P.live.card : ℝ) + 2 * V + D) / M < eps ^ 2 ∧
        (P.fixed.card : ℝ) ≤ 12 * 24 / m M ^ (1 / 8 : ℝ) * m M :=
  terminal_budget

-- The arithmetic core at the smallest scale `μ = 2^64`, `L = μ`, with the largest allowed
-- leaf `n = 24 μ^8`, quadruple count `Q = 1024 n L³` and progression count
-- `P = 734·2^32·μ^12`, just under the `progressions` bound `P² ≤ 39 (24 μ^8)³ L`.
example :
    let x : ℝ := 2 ^ 64
    let n : ℝ := 24 * x ^ 8
    let Q : ℝ := 1024 * n * x ^ 3
    (n + 2 * (2 * (n + 3 * Q)) +
        Erdos530Gap93.loss4 n (2 ^ 64) 2 (32 * ((2 ^ 64 : ℕ) : ℝ) ^ 2 + 8 * (2 ^ 64 : ℕ))
          (x ^ 6) (734 * 2 ^ 32 * x ^ 12) Q) / (x ^ 8) ^ 2 < eps ^ 2 := by
  intro x n Q
  exact TerminalBudgetProof.budget_arith (x := x) (n := n) (Q := Q) (P := 734 * 2 ^ 32 * x ^ 12)
    (L := 2 ^ 64) le_rfl (by norm_num [x]) (by norm_num [x]) (by norm_num [n, x]) le_rfl
    (by norm_num [Q, x]) (by norm_num [x]) (by norm_num [x])

end ErdosSwarm.Erdos530Marginal

/-- info: 'ErdosSwarm.Erdos530Marginal.terminal_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.terminal_budget
