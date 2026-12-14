# Erdős #409 (σ variant) for 1 < n ≤ 10000

FC `409.lean` asks whether the iteration `n ↦ σ(n) − 1` reaches a prime from every `n > 1`.
It states this twice, both tagged research open:
`erdos_409.variants.sigma_termination (n) (hn : n > 1)` (line 149) and
`erdos_409.variants.sigma_prime_termination : ∀ n > 1, …` (line 195).
`ErdosSwarm/Erdos409SigmaSmall.lean` proves both for n ≤ 500 with linear-time trial division;
this module goes to n ≤ 10000 and imports only FC.

## Lean-checked

`ErdosSwarm/Erdos409SigmaTenK.lean`:
- `sigma_termination_le_10000`: `erdos_409.variants.sigma_termination` with `n ≤ 10000` added;
- `sigma_prime_termination_le_10000`: `erdos_409.variants.sigma_prime_termination` with
  `n ≤ 10000` added.

How:
- `sum_g` and `sq_eq` prove `sigma_eq : σ 1 n = sq n 1 n`. `sq` runs over `x` with `x² ≤ n`
  and adds `x + n / x` for each divisor `x` with `x² < n`, and `x` when `x² = n`. The pairing
  is `Nat.sum_div_divisors`: for `x ∣ n`, `x² < n` iff `(n / x)² > n`.
- `prime_of_isP`: trial division up to `√n`, through `Nat.prime_def_le_sqrt`.
- `exists_of_reaches` turns `reaches f n = true` (a prime among the first `f` terms of
  `n, σ n − 1, …`) into the FC conclusion.
- `reach_0` … `reach_9` check `reaches 18 n` for `2 ≤ n ≤ 10000` in blocks of 1000, one
  `decide +kernel` each. `all_reach` puts the blocks together.

`sq`, `pf` (the prime test's loop) and `reaches` are written with `Nat.rec` and `Bool.rec`.
On n ≤ 1000 this made the kernel check about twice as fast as the same functions written with
the equation compiler (13 s against 24 s for the whole file, with the import). No
`native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.

The fixture `CheckTenK.lean` restates both FC bodies token for token, checks them against
`type_of%` by `rfl`, applies the theorems with `n ≤ 10000` added, evaluates `sq` on 36, 9973
and 0, and pins the axioms.

## Computation only (not Lean-checked)

`python3 -I experiments/erdos409/sigma-tenk/check.py ErdosSwarm/Erdos409SigmaTenK.lean` prints
ALL PASS (stdlib, about 1 s). It checks that the blocks cover 2..10000 with no gap and share the
fuel 18, recomputes every orbit with separate code (σ from the prime factorisation), compares
the module's paired sum with σ for every v ≤ 20000 and every orbit value, and checks the
docstring's numbers: the longest orbit is that of 8373 (17 steps), and the largest prime
reached is 384143, from 9216.

Python, not Lean: every n ≤ 2·10⁴ reaches a prime. The longest orbits take 24 steps
(n = 16804 and n = 16876). The √n loop count for n ≤ 2·10⁴ is about 3 times that for n ≤ 10⁴, so a kernel
check that far would take roughly three times as long.
