# Erdős #1: the Erdős–Moser lower bound (`erdos_1.variants.lb`)

Formal Conjectures states `Erdos1.erdos_1.variants.lb`: there is `o = o(1)` such that every
sum-distinct `A ⊆ {1, …, N}` has `(1/4 - o(|A|)) 2^|A| / √|A| ≤ N`.

**Lean-checked** (`ErdosSwarm/Erdos1Lb.lean`, exported as `ErdosSwarm.Results.erdos_1_variants_lb`):
the statement holds with `o = 0`. The proof is the second-moment argument, made exact:

1. `sum_powerset_sq`: `∑_{S ⊆ A} (2 ∑ S - ∑ A)² = 2^|A| ∑_{a ∈ A} a²` (induction on `A`).
2. Sum-distinctness makes the `2^n` integers `x_S = 2 ∑ S - ∑ A` distinct.
3. `sum_range_sq_le`: any `m` distinct integers have `∑_{j < m} j² ≤ 4 ∑ x²`, because the
   largest `|x|` is at least `(m - 1) / 2`. With `6 ∑_{j < m} j² = (m - 1) m (2m - 1)`
   (`six_sum_range_sq`) and `a ≤ N`, this gives `(m - 1)(2m - 1) ≤ 24 n N²` for `m = 2^n`.
4. `four_pow_le`: `4^n ≤ 16 n N²` for nonempty `A`. For `n ≥ 3`, `m ≥ 8` gives
   `3m² ≤ 2(m - 1)(2m - 1)`. For `n ≤ 2` it follows from `N ≥ 1`.
5. `lb`: `2^n ≤ 4 N √n`. The case `A = ∅` is `0 ≤ N`, since `√0 = 0`.

The constant this argument gives is `1/√12 ≈ 0.289 > 1/4`. `erdos_1.variants.lb_strong`
(`√(2/π)`, Dubroff–Fox–Xu) is not attempted.

Check, from the repository root, after `lake build`:

```
lake env lean -DwarningAsError=true experiments/erdos1/CheckLb.lean
```

The expected output is empty. The fixture restates FC's text token for token, checks the
export against `type_of%`, and pins the axioms to `[propext, Classical.choice, Quot.sound]`.
