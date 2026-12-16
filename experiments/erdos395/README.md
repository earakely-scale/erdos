# Erdős #395: the radius `1` version fails

`ErdosSwarm/Erdos395One.lean` proves FC's `Erdos395.erdos_395.variants.one`: Erdős's original
reverse Littlewood–Offord question, with `√2` replaced by `1`, has a negative answer. It is
exported as `ErdosSwarm.Results.erdos_395_variants_one` via `type_of%`.

## Proof (Lean-checked)

The counterexample is Carnielli–Carolino's, at `n = 2`: take `z = (1, i)`.

1. `norm_zOneI`: both entries are unit vectors.
2. `one_lt_norm_sum`: for `ε₀, ε₁ = ±1`, `|ε₀ + ε₁ i|² = ε₀² + ε₁² = 2 > 1`.
3. `signedSumCount_one_I`: so `signedSumCount (1, i) 1 = 0`.
4. `one`: if `c > 0` worked for all `n`, then at `n = 2` we would get `c / 2 ≤ 0 / 4 = 0`.

Lean-checked: the statement above, with no extra hypotheses. Out of scope: FC's main
`erdos_395` (the `√2` version, solved by He–Juškevičius–Narayanan–Spiro) and
`variants.sharp`.

## Check

```
lake env lean -DwarningAsError=true experiments/erdos395/CheckOne.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text
token for token (namespace `Erdos395`). It also checks `norm_zOneI` and
`signedSumCount_one_I`, and pins the axioms to `[propext, Classical.choice, Quot.sound]`.
