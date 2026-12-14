import ErdosSwarm

/-! Check S3 (`terminal_budget_eventually`, `leaf_count_eventually`) of the Erdős #530 split
through the root. -/

namespace ErdosSwarm.Erdos530Marginal

open Finset Filter Topology ErdosSwarm.Erdos530Gap
open scoped Classical

-- (i) For every cap `A > 0` and window error `ε > 0`, eventually in `M`: every final leaf of a
-- container `C ⊆ host M` with `|C| ≤ A m` has `TerminalPacking` with `(|U| + 2V + D)/M < ε²`
-- and at most `r M · m` fixed sites, where `r M = 12 A / m^(1/8)`.
example {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ Erdos530Gap93.leavesT C (Erdos530Gap93.Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
          ((P.live.card : ℝ) + 2 * V + D) / M < ε ^ 2 ∧
          (P.fixed.card : ℝ) ≤ 12 * A / m M ^ (1 / 8 : ℝ) * m M :=
  terminal_budget_eventually hA hε

-- The record rate `r M = 12 A / m^(1/8)` tends to `0`.
example (A : ℝ) : Tendsto (fun M : ℕ => 12 * A / m M ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
  tendsto_record_rate A

-- (ii) For every rate `ρ > 0` and cost with `cost M / m → 0`, eventually in `M`, every such `C`
-- gives `exp(cost M) · #leaves · exp(−ρ m) < 1/(M + 1)`.
example {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) {cost : ℕ → ℝ}
    (hcost : Tendsto (fun M => cost M / m M) atTop (𝓝 0)) :
    ∀ᶠ M : ℕ in atTop, ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ A * m M →
      Real.exp (cost M) *
          ((Erdos530Gap93.leavesT C (Erdos530Gap93.Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊)).card :
            ℝ) *
        Real.exp (-ρ * m M) < 1 / ((M : ℝ) + 1) :=
  leaf_count_eventually hA hρ hcost

-- The cost hypothesis of (ii) is satisfiable: with zero cost the leaf count alone is beaten.
example {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) :
    ∀ᶠ M : ℕ in atTop, ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ A * m M →
      ((Erdos530Gap93.leavesT C (Erdos530Gap93.Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊)).card :
          ℝ) * Real.exp (-ρ * m M) < 1 / ((M : ℝ) + 1) := by
  filter_upwards [leaf_count_eventually (cost := fun _ => 0) hA hρ (by simp)] with M h
  intro C hC hcard
  simpa using h hC hcard

-- (i) specializes to the row's cap `24` and window error `eps`, eventually in `M`.
example : ∀ᶠ M : ℕ in atTop, ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 24 * m M →
    ∀ P ∈ Erdos530Gap93.leavesT C (Erdos530Gap93.Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
      ∃ V D : ℝ, TerminalPacking M P.graph P.live V D ∧
        ((P.live.card : ℝ) + 2 * V + D) / M < eps ^ 2 ∧
        (P.fixed.card : ℝ) ≤ 12 * 24 / m M ^ (1 / 8 : ℝ) * m M :=
  terminal_budget_eventually (by norm_num) (by norm_num [eps])

-- The arithmetic core at `μ = L = 2^64` with cap `a = 25` and `ε = 1`, at the largest allowed
-- leaf `n = 25 μ^8`, `Q = 1024 n L³` and a progression count `P = μ^12` (so `P² ≤ 39 (25 μ^8)³ L`).
example :
    let x : ℝ := 2 ^ 64
    let n : ℝ := 25 * x ^ 8
    let Q : ℝ := 1024 * n * x ^ 3
    (n + 2 * (2 * (n + 3 * Q)) +
        Erdos530Gap93.loss4 n (2 ^ 64) 2 (32 * ((2 ^ 64 : ℕ) : ℝ) ^ 2 + 8 * (2 ^ 64 : ℕ))
          (x ^ 6) (x ^ 12) Q) / (x ^ 8) ^ 2 < 1 ^ 2 := by
  intro x n Q
  exact TerminalBudgetA.budget_arith_cap (a := 25) (x := x) (n := n) (Q := Q) (P := x ^ 12)
    (L := 2 ^ 64) (by norm_num) le_rfl (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
    (by norm_num [x]) (by norm_num [n, x]) le_rfl (by norm_num [Q, x]) (by norm_num [x])
    (by norm_num [x])

end ErdosSwarm.Erdos530Marginal

/-- info: 'ErdosSwarm.Erdos530Marginal.terminal_budget_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.terminal_budget_eventually

/-- info: 'ErdosSwarm.Erdos530Marginal.tendsto_record_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.tendsto_record_rate

/-- info: 'ErdosSwarm.Erdos530Marginal.leaf_count_eventually' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.leaf_count_eventually
