# Erdős #962: Tao's upper bound `k(n) ≤ (1 + o(1)) √n`

FC `Erdos962.erdos_962.variants.tao_upper_bound` (research solved, `sorry` upstream) is exported in
`ErdosSwarm/Results.lean` as `erdos_962_variants_tao_upper_bound`, proved in
`ErdosSwarm/Erdos962Tao.lean` with `ε = 0`.

**[Lean-checked]** `k(n)² ≤ n` for every `n`, so `k(n) ≤ √n`. Here `k(n)` is the largest `k ≤ n` such
that some `m ≤ n` has each of `m + 1, …, m + k` divisible by a prime `> k`. The window contains the
multiple `k t` of `k` with `t = ⌊m/k⌋ + 1`. Its prime factor `p > k` can't divide `k`, so `p ∣ t` and
`t ≥ k + 1`, which gives `k (k + 1) ≤ m + k ≤ n + k`. The bound is attained at `n = 4`
(`m = 4`: `5`, `6 = 2 · 3`), so `k 4 = 2`; the fixture checks this.

Not covered: the main conjecture `log k(n) ≤ (log n)^{1/2 + o(1)}` (open) and Tang's lower bound
`variants.tang_lower_bound`.

Check (from the repository root, after `scripts/check.sh`; empty output expected):

```
lake env lean -DwarningAsError=true experiments/erdos962/CheckTao.lean
```
