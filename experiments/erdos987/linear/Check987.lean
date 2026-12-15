import ErdosSwarm
import ErdosSwarm.Results

/-!
# Fixture for `ErdosSwarm.Erdos987Linear`

Run from the repository root, after the root build:
`lake env lean -DwarningAsError=true experiments/erdos987/linear/Check987.lean`

FC `987.lean`'s three linear upper bounds, restated token for token and checked against
`type_of%` by `rfl`; the Results exports; the sharp partial-sum bound behind them; and the axioms,
pinned.
-/

namespace Erdos987

open scoped ExponentialSum

example : (type_of% @Erdos987.erdos_987.variants.linear_upper_bound) =
    ∃ (x : ℕ → ℝ) (_ : ∀ j : ℕ, x j ∈ Set.Ico (0 : ℝ) 1),
      ∀ k : ℕ, 1 ≤ k → A x k ≤ ((k : ℝ) : EReal) := rfl

example : (type_of% @Erdos987.erdos_987.variants.linear_upper_bound_clunie) =
    ∃ (x : ℕ → ℝ) (_ : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1),
      ∀ k : ℕ, 1 ≤ k → A x k ≤ (((k : ℝ) + 1) : EReal) := rfl

example : (type_of% @Erdos987.erdos_987.variants.linear_upper_bound_weak) =
    ∃ (x : ℕ → ℝ) (_ : ∀ j : ℕ, x j ∈ Set.Ioo (0 : ℝ) 1),
      ∀ k : ℕ, 1 ≤ k → A x k ≤ ((2 * k : ℝ) : EReal) := rfl

example : type_of% @Erdos987.erdos_987.variants.linear_upper_bound :=
  ErdosSwarm.Results.erdos_987_variants_linear_upper_bound

example : type_of% @Erdos987.erdos_987.variants.linear_upper_bound_clunie :=
  ErdosSwarm.Results.erdos_987_variants_linear_upper_bound_clunie

example : type_of% @Erdos987.erdos_987.variants.linear_upper_bound_weak :=
  ErdosSwarm.Results.erdos_987_variants_linear_upper_bound_weak

-- The sharp bound: for `k = 2^v u` with `u` odd, every partial sum has norm at most `2^v`.
example (u : ℤ) (hu : Odd u) (v n : ℕ) :
    ‖∑ j ∈ Finset.range n, e ((2 : ℝ) ^ v * u * ErdosSwarm.Erdos987.vdc j)‖ ≤ 2 ^ v :=
  ErdosSwarm.Erdos987.norm_F_le u hu v n

end Erdos987

/--
info: 'ErdosSwarm.Results.erdos_987_variants_linear_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_987_variants_linear_upper_bound

/--
info: 'ErdosSwarm.Results.erdos_987_variants_linear_upper_bound_clunie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_987_variants_linear_upper_bound_clunie

/--
info: 'ErdosSwarm.Results.erdos_987_variants_linear_upper_bound_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_987_variants_linear_upper_bound_weak
