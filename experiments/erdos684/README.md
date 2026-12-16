# Erdős #684: the small-prime part of `C(n, k)` is `1` for `k ≤ (log n)/8`, infinitely often

FC `Erdos684.erdos_684.lower_bound` (research solved, `sorry` upstream) is exported in
`ErdosSwarm/Results.lean` as `erdos_684_lower_bound`, proved in `ErdosSwarm/Erdos684Lower.lean`.

**[Lean-checked]** For every `K ≥ 2`, put `n = lcm(1, …, K) · K# - 1`. Then `n > 1`, `n ≥ K`, and
every `k ≤ (log n)/8` has `smallPrimePart n k = ∏_{p ≤ k} p ^ v_p(C(n, k)) = 1`.

- Lucas (`not_dvd_choose`): if `p ^ a ∣ n + 1` and `k < p ^ a` then `p ∤ C(n, k)`. By induction on `a`
  with Mathlib's `Choose.choose_modEq_choose_mod_mul_choose_div_nat`: `n % p = p - 1`, `C(p - 1, j)`
  is prime to `p`, and `p ^ (a - 1) ∣ n / p + 1`.
- For a prime `p ≤ K`, `p ^ (log_p K + 1)` divides `lcm(1, …, K) · K#` and exceeds `K`, so the
  small-prime part is `1` for every `k ≤ K`.
- Chebyshev (Mathlib): `log n < ψ(K) + θ(K) ≤ (log 4 + 4) K + (log 4) K ≤ 8 K`, so `k ≤ (log n)/8`
  forces `k ≤ K`.

Not covered: `erdos_684.upper_bound` (`f(n) ≪ (log n)²`) and the sharper constant `1/2 - o(1)`.

Check (from the repository root, after `scripts/check.sh`; empty output expected):

```
lake env lean -DwarningAsError=true experiments/erdos684/CheckLower.lean
```
