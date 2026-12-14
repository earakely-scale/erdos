import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos409SigmaTenK`

FC `409.lean`, lines 149–150 (`erdos_409.variants.sigma_termination`) and 195–196
(`erdos_409.variants.sigma_prime_termination`), restated token for token, except that the first
writes the hypothesis `(hn : n > 1)` as `n > 1 →`. Each restated body is checked against its
`type_of%` by `rfl`, then proved with `n ≤ 10000` added, and the axioms are pinned.
-/

namespace Erdos409

open scoped ArithmeticFunction.sigma

example : (type_of% Erdos409.erdos_409.variants.sigma_termination) =
    ∀ (n : ℕ), n > 1 →
    ∃ i, (σ 1 · - 1)^[i] n |>.Prime := rfl

example : ∀ (n : ℕ), n > 1 → n ≤ 10000 →
    ∃ i, (σ 1 · - 1)^[i] n |>.Prime :=
  ErdosSwarm.Erdos409SigmaTenK.sigma_termination_le_10000

example : (type_of% Erdos409.erdos_409.variants.sigma_prime_termination) =
    ∀ n > 1, ∃ i, (σ 1 · - 1)^[i] n |>.Prime := rfl

example : ∀ n > 1, n ≤ 10000 → ∃ i, (σ 1 · - 1)^[i] n |>.Prime :=
  ErdosSwarm.Erdos409SigmaTenK.sigma_prime_termination_le_10000

-- `σ 1 n = sq n 1 n` on a perfect square (σ 36 = 91), a prime and `0`.
example : ErdosSwarm.Erdos409SigmaTenK.sq 36 1 36 = 91 := by decide +kernel
example : ErdosSwarm.Erdos409SigmaTenK.sq 9973 1 9973 = 9974 := by decide +kernel
example : ErdosSwarm.Erdos409SigmaTenK.sq 0 1 0 = 0 := by decide +kernel

/--
info: 'ErdosSwarm.Erdos409SigmaTenK.sigma_termination_le_10000' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos409SigmaTenK.sigma_termination_le_10000

/--
info: 'ErdosSwarm.Erdos409SigmaTenK.sigma_prime_termination_le_10000' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos409SigmaTenK.sigma_prime_termination_le_10000

end Erdos409
