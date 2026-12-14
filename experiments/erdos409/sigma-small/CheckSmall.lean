import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos409SigmaSmall`

FC `409.lean`, lines 149–150 (`erdos_409.variants.sigma_termination`) and 195–196
(`erdos_409.variants.sigma_prime_termination`), restated token for token, except that the first
writes the hypothesis `(hn : n > 1)` as `n > 1 →`. Each restated body is checked against its
`type_of%` by `rfl`, then proved with `n ≤ 500` added, and the axioms are pinned.
-/

namespace Erdos409

open scoped ArithmeticFunction.sigma

example : (type_of% Erdos409.erdos_409.variants.sigma_termination) =
    ∀ (n : ℕ), n > 1 →
    ∃ i, (σ 1 · - 1)^[i] n |>.Prime := rfl

example : ∀ (n : ℕ), n > 1 → n ≤ 500 →
    ∃ i, (σ 1 · - 1)^[i] n |>.Prime :=
  ErdosSwarm.Erdos409SigmaSmall.sigma_termination_le_500

example : (type_of% Erdos409.erdos_409.variants.sigma_prime_termination) =
    ∀ n > 1, ∃ i, (σ 1 · - 1)^[i] n |>.Prime := rfl

example : ∀ n > 1, n ≤ 500 → ∃ i, (σ 1 · - 1)^[i] n |>.Prime :=
  ErdosSwarm.Erdos409SigmaSmall.sigma_prime_termination_le_500

/--
info: 'ErdosSwarm.Erdos409SigmaSmall.sigma_termination_le_500' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos409SigmaSmall.sigma_termination_le_500

/--
info: 'ErdosSwarm.Erdos409SigmaSmall.sigma_prime_termination_le_500' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos409SigmaSmall.sigma_prime_termination_le_500

end Erdos409
