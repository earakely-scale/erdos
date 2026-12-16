# Erdős #888: the primes give `|A| ≫ n / log n`

`ErdosSwarm/Erdos888Primes.lean` proves FC's `Erdos888.erdos_888.variants.primes`: the largest
`A ⊆ {1, …, n}` such that `a ≤ b ≤ c ≤ d` in `A` with `abcd` a square forces `ad = bc` has
`|A| ≫ n / log n`. It is exported as `ErdosSwarm.Results.erdos_888_variants_primes` via
`type_of%`.

## Proof (Lean-checked)

1. `dvd_of_isSquare_mul`: if `p` is prime and `p · m` is a square, then `p ∣ m`.
2. `requiredCondition_primes`: let `a ≤ b ≤ c ≤ d` be primes in `(0, n]` with `abcd` a square.
   If `a < b`, then `a ∣ bcd`, so `a` equals one of `b, c, d`, which are all larger. So `a = b`,
   and in the same way (`d ∣ abc`) `c = d`. Hence `ad = bc`.
3. `primeCounting_le`: so `π n ≤ Nat.findGreatest (p n) n`.
4. `primes`: Mathlib's `Chebyshev.pi_ge` gives `π n · log n ≥ n log 2 − log (n + 1)`, which is at
   least `(log 2 / 2) n` for large `n`. So `n / log n ≤ (2 / log 2) · findGreatest (p n) n`
   eventually.

Lean-checked: the statement above, with no extra hypotheses. Out of scope: the main `Θ` statement,
`variants.sarkozy` (`|A| = o(n)`) and `variants.semiprimes` (`(1 + o(1)) n log log n / log n`).

## Check

```
lake env lean -DwarningAsError=true experiments/erdos888/CheckPrimes.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text
token for token (namespace `Erdos888`, `open Filter`, `open scoped Classical in`), checks
`requiredCondition_primes` and `primeCounting_le`, checks that `{1, 2, 8}` fails the condition
(so it is not vacuous), and pins the axioms to `[propext, Classical.choice, Quot.sound]`.
