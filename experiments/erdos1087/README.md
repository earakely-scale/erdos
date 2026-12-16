# Erdős #1087: Erdős–Purdy, `f(n) ≪ n^{7/2}` degenerate four-sets

`ErdosSwarm/Erdos1087Upper.lean` proves FC's `Erdos1087.erdos_1087.variants.upper`:
`(fun n ↦ (f n : ℝ)) =O[atTop] fun n ↦ n ^ (7/2)`. Here `f n` is FC's largest number of four-point
subsets of an `n`-point set in `ℝ²` with two equal distances among their six. The proof gives
`f(n)² ≤ 16 n⁷`, so `f(n) ≤ 4 n^{7/2}` for every `n`. It is exported as
`ErdosSwarm.Results.erdos_1087_variants_upper` via `type_of%`.

## Proof (Lean-checked)

1. `exists_pairs`: a degenerate four-set `S` has ordered pairs `(x, y)`, `(z, w)` of distinct
   points with `|xy| = |zw|` that are not the same unordered pair. Otherwise each distance value
   has at most 2 of the 12 ordered pairs, so there are at least 6 values.
2. `degenerate_subset`: if the two pairs share a point, `S` is `{a, b, c, t}` for an isosceles triple
   `(a; b, c)` (`b ≠ c`, `|ab| = |ac|`) and some `t ∈ P`. Otherwise `S = {x, y, z, w}`. So
   `degenerateCount P ≤ T·n + Q`, where `T` counts isosceles triples and `Q` counts ordered pairs of
   ordered pairs at equal distances.
3. `sq_card_le` (Kővári–Sós–Turán double counting): for `R ⊆ A × B` where every two distinct
   `a, a'` share at most `K` neighbours, `|R|² ≤ |B| (|R| + |A|² K)`.
4. Two circles with distinct centres meet in at most two points
   (`ErdosSwarm.Erdos652.card_le_two_of_dist_eq`). With `A = P` and `B = P × P` (apex against base,
   `K = 2n`), this gives `T² ≤ 4 n⁵` (`sq_card_isosceles_le`). With `A = B = P` at one distance
   (`K = 2`), it gives `M² ≤ 4 n³` (`sq_card_dist_le`). Cauchy–Schwarz over the at most `n²` first
   pairs gives `Q² ≤ 4 n⁷` (`sq_card_equalPairs_le`).
5. `(Tn + Q)² ≤ 2 (T²n² + Q²) ≤ 16 n⁷` (`sq_degenerateCount_le`, `sq_f_le`, `f_le`).

Lean-checked: the FC statement above, with no extra hypotheses. Out of scope: FC's main
`erdos_1087` (`f(n) ≪ n^{3+ε}`, open) and `variants.lower` (`n³ log n ≪ f(n)`, Erdős–Purdy's
construction).

## Check

```
lake env lean -DwarningAsError=true experiments/erdos1087/CheckUpper.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text token for
token (namespace `Erdos1087`). It also checks the explicit constant `f(n) ≤ 4 n^{7/2}` and the three
counting bounds, and it pins the axioms to `[propext, Classical.choice, Quot.sound]`.
