# Erdős #409 (σ variant) for 1 < n ≤ 500

FC `409.lean` asks whether the iteration `n ↦ σ(n) − 1` reaches a prime from every `n > 1`.
It states this twice, both tagged research open:
`erdos_409.variants.sigma_termination (n) (hn : n > 1)` (line 149) and
`erdos_409.variants.sigma_prime_termination : ∀ n > 1, …` (line 195).

## Lean-checked

`ErdosSwarm/Erdos409SigmaSmall.lean`:
- `sigma_termination_le_500`: `erdos_409.variants.sigma_termination` with `n ≤ 500` added;
- `sigma_prime_termination_le_500`: `erdos_409.variants.sigma_prime_termination` with `n ≤ 500`
  added.

How: `sigma_eq` proves `σ 1 n = sigAux n n` (trial division over `d ≤ n`), `isP_iff` is a
trial-division primality test, and `exists_of_reaches` turns `reaches f n = true` (a prime among
the first `f` terms of `n, σ n − 1, …`) into the FC conclusion. `all_reach` checks
`reaches 14 n` for `2 ≤ n ≤ 500` by `decide +kernel`. No `native_decide`; the axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The fixture `CheckSmall.lean` restates both FC bodies token for token, checks them against
`type_of%` by `rfl`, applies the theorems with `n ≤ 500` added, and pins the axioms.

## Computation only (not Lean-checked)

`python3 -I experiments/erdos409/sigma-small/check.py ErdosSwarm/Erdos409SigmaSmall.lean`
recomputes the orbits with separate code (σ from the prime factorisation) and prints ALL PASS.
The longest orbit for n ≤ 500 is that of 468: 13 steps, ending at the prime 11423.

Python, not Lean: every n ≤ 2·10⁴ reaches a prime, the longest orbit being 24 steps (n = 16804).
The linear-time `sigAux` makes the kernel check too slow past n ≈ 500 (n ≤ 1000 hit the kernel's
deterministic timeout). Going further needs a √n divisor sum and a √n prime test.
