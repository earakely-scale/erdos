# Erdős #233: the lower bound `N (log N)² ≪ ∑_{n < N} g_n²`

FC `Erdos233.erdos_233.variants.lower_bound` (research solved, `sorry` upstream) is exported in
`ErdosSwarm/Results.lean` as `erdos_233_variants_lower_bound`, proved in
`ErdosSwarm/Erdos233Lower.lean`.

**[Lean-checked]** `N (log N)² = O(∑_{n < N} g_n²)`, where `g_n = p_{n+1} − p_n` and `p_0 = 2`.
The gaps telescope to `p_N − 2` (accepted `ErdosSwarm.Erdos5.sum_primeGap`), so Cauchy–Schwarz gives
`(p_N − 2)² ≤ N ∑_{n < N} g_n²` for every `N` (`sq_sub_two_le`). Chebyshev's bound gives
`p_N ≥ c N log N` eventually with `c = 1/4` (accepted `ErdosSwarm.Erdos5.le_nth_prime`), and
`c N log N ≥ 8` for large `N`, so `p_N − 2 ≥ c N log N / 2`. Hence
`c² N (log N)² / 4 ≤ ∑_{n < N} g_n²` eventually: the `O` constant is `4 / c² = 64`.
The prime number theorem is not needed.

Not covered: the main conjecture `∑_{n < N} g_n² = O(N (log N)²)` (open) and Cramér's upper bounds
`variants.upper_bound` and `variants.upper_bound_unconditional`.

Check (from the repository root, after `scripts/check.sh`; empty output expected):

```
lake env lean -DwarningAsError=true experiments/erdos233/CheckLower.lean
```
