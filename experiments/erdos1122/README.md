# Erdős #1122: monotone additive functions are `c log n` (Erdős 1946)

`ErdosSwarm/Erdos1122Monotone.lean` proves FC's `Erdos1122.erdos_1122.variants.monotone`: if
`f : ℕ → ℝ` is additive (`f(ab) = f(a) + f(b)` for coprime `a, b > 0`) and `f(n) ≤ f(n + 1)` for
all `n ≥ 1`, then `f(n) = c log n` for some `c` and all `n > 0`. It is exported as
`ErdosSwarm.Results.erdos_1122_variants_monotone` via `type_of%`. Only additivity on coprime
pairs is assumed, so complete additivity on prime powers has to be derived.

## Proof (Lean-checked)

0. `f_one`, `nonneg`, `mono_of_le`: `f(1) = 0`, so `f ≥ 0` on `n ≥ 1`, and `f` is monotone there.
1. `pow_two_add_one_le`, `le_of_le_pow`: `2^(K+1) + 1` is odd, so
   `f(2^(K+2) + 1) ≤ f(2(2^(K+1) + 1)) = f(2) + f(2^(K+1) + 1)`. Hence
   `f(n) ≤ K f(2) + f(3)` for `1 ≤ n ≤ 2^(K+1) + 1`.
2. `sandwich`: for a prime `p`, `k ≥ 0` and `m = pt + 1`,
   `p^k (p²t + p − 1) ≤ p^(k+1) m ≤ p^k (p²t + p + 1)`, and all three products are of coprime
   factors. So `f(p^(k+1)) − f(p^k)` and (taking `k = 0`) `f(p)` both lie in
   `[f(pm − 1) − f(m), f(pm + 1) − f(m)]`.
3. `pow_succ_eq`: with `D = f(p^(k+1)) − f(p^k) − f(p)`, step 2 gives
   `|D| ≤ f(p²t + p + 1) − f(p²t + p − 1)`. These intervals are disjoint in `t`, so telescoping
   gives `T |D| ≤ f(p²T + p − 1)`. With `T = 2^j` and step 1, `2^j |D| ≤ j f(2) + 2p f(2) + f(3)`
   for all `j`, so `D = 0` (`nonpos_of_pow_two_mul_le_linear`). Then `prime_pow`:
   `f(p^k) = k f(p)`.
4. `ratio_le`: for primes `p, q` and `k = 2^i`, let `j = Nat.log p (q^k)`. Then
   `k f(q) = f(q^k) ≤ f(p^(j+1)) = (j + 1) f(p)` and `j log p ≤ k log q`, so
   `k (f(q) log p − f(p) log q) ≤ f(p) log p` for all `i`, and `f(q) log p ≤ f(p) log q`.
5. `monotone_eq_log`: by step 4 both ways, `f(p) = c log p` with `c = f(2)/log 2`. Induction on
   prime powers and coprime products (`Nat.recOnPosPrimePosCoprime`) gives `f(n) = c log n`.

Lean-checked: the FC statement above, with no extra hypotheses. Out of scope: FC's main
`erdos_1122` (density-zero exceptional set, open) and `variants.sub_tendsto_zero`
(`f(n + 1) − f(n) → 0`).

## Check

```
lake env lean -DwarningAsError=true experiments/erdos1122/CheckMonotone.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text
token for token (namespace `Erdos1122`, `open Filter`, `open scoped Topology`). It replays the
growth bound, `f(p^k) = k f(p)` and the prime ratio inequality, and pins the axioms to
`[propext, Classical.choice, Quot.sound]`.
