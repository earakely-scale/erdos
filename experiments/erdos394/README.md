# Erdős #394: `∑_{n ≤ x} t₂(n) ≫ x² / log x`

`ErdosSwarm/Erdos394Lower.lean` proves FC's `Erdos394.erdos_394.variants.lower_bound`. Here
`t₂(n)` is the least `m > 0` with `n ∣ m(m+1)`. It is exported as
`ErdosSwarm.Results.erdos_394_variants_lower_bound` via `type_of%`.

## Proof (Lean-checked)

1. `pred_le_t_two`: if `p` is prime and `p ∣ m(m+1)` with `m > 0`, then `p ∣ m` or `p ∣ m + 1`,
   so `m ≥ p − 1`. Hence `t₂(p) ≥ p − 1`.
2. `mul_theta_sub_le_sum`: for `y ≤ n`, each prime `p ∈ (y, n]` has
   `t₂(p) ≥ y ≥ y · log p / log n`. Summing over these primes gives
   `(y / log n)(θ(n) − θ(y)) ≤ ∑_{k ≤ n} t₂(k)`.
3. `lower_bound`: take `y = ⌊n/4⌋`. Mathlib gives `θ(n) ≥ n log 2 − log(n+1) − 2√n log n`
   (`Chebyshev.theta_ge`) and `θ(y) ≤ y log 4 ≤ (n/2) log 2` (`Chebyshev.theta_le_log4_mul_x`).
   Since `√n log n = o(n)` (`sqrt_mul_log_isLittleO`), eventually `θ(n) − θ(y) ≥ (n/4) log 2`.
   With `y ≥ n/8` this gives `∑_{k ≤ n} t₂(k) ≥ (log 2 / 32) n² / log n`, so the `O`-constant
   is `32 / log 2`. PNT isn't needed.

Lean-checked: the statement above, with no extra hypotheses. Out of scope: FC's `parts.i`,
`parts.ii`, `variants.hall_bound`, `variants.hall_conjecture`, `variants.factorial_gap_conjecture`
and `variants.factorial_gap_10`.

## Check

```
lake env lean -DwarningAsError=true experiments/erdos394/CheckLower.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text
token for token (namespace `Erdos394`, `open Nat Filter Finset`,
`open scoped Asymptotics Topology Nat`). It also checks `pred_le_t_two` and
`mul_theta_sub_le_sum`, checks that `t₂(7) = 6` (so step 1 is sharp), and pins the axioms to
`[propext, Classical.choice, Quot.sound]`.
