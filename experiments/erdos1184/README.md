# Erdős #1184: the upper bound `f(n,k) < k(α − 1) + k / log k`

`ErdosSwarm/Erdos1184Upper.lean` proves FC's `Erdos1184.erdos_1184.variants.upper`
(Erdős [Er76e, Theorem 3]) for every real `α`, `k ≥ 2` and `n ≤ k^α − k`. It is exported as
`ErdosSwarm.Results.erdos_1184_variants_upper` via `type_of%`. Before this, only the case
`α ≥ 2` was on main (`ErdosSwarm.Erdos1184.upper_of_two_le`, from the trivial `f ≤ k`).

## Proof (Lean-checked)

1. `succ_pow_f_le_choose`: for `1 ≤ i ≤ k` with `P(n+i) > k`, the primes `P(n+i)` are distinct,
   since two of `n+1, …, n+k` differ by less than `k < P`. Each divides
   `(n+1)⋯(n+k) = k! · C(n+k,k)` and not `k!`, so their product divides `C(n+k,k)` and
   `(k+1)^f(n,k) ≤ C(n+k,k)`.
2. `upper`: `C(n+k,k) ≤ (n+k)^k / k!` (Mathlib `Nat.choose_le_pow_div`), `n + k ≤ k^α` and
   `k^k / k! ≤ e^k` give `k^f · k^k < k^{αk} · e^k`. Taking logarithms gives
   `f log k < k(α − 1) log k + k`.

Lean-checked: the statement above, with no extra hypotheses. Out of scope: FC's
`variants.lower` (Erdős's matching lower bound for `n > k^α − k`) and the Dickman-function
asymptotics of the main problem.

## Check

```
lake env lean -DwarningAsError=true experiments/erdos1184/CheckUpper.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text
token for token (namespace `Erdos1184`, `open Filter`, `open scoped Topology`), checks
`succ_pow_f_le_choose` and the case `α = 3/2`, and pins the axioms to
`[propext, Classical.choice, Quot.sound]`.
