# Erdős #357: Weisenberg's lower bound `f n ≥ (2 + o(1)) √n`

**Lean-checked.** `ErdosSwarm/Erdos357Weisenberg.lean` proves FC's
`Erdos357.erdos_357.variants.weisenberg` (research solved, `sorry` upstream), exported in
`ErdosSwarm/Results.lean` as `erdos_357_variants_weisenberg` via `type_of%`.

Construction: with `s = ⌊√n⌋` and `k = 2s − 2`, the top `k` integers `n − k + 1, …, n` have pairwise
distinct sums over runs of consecutive terms. Runs of equal length are ordered by their start, and every
run of length `L` sums to less than every run of length `L + 1`, because
`L² + L + c − kL ≥ (s − L − 1)² + L + 2 > 0` when `n ≥ s²` (lemma `key`). Hence `2⌊√n⌋ − 2 ≤ f n`
(`le_f`), and `o n = −4/√n` gives the FC statement.

Check, from the repository root, after `lake build`:

```
lake env lean -DwarningAsError=true experiments/erdos357/CheckWeisenberg.lean
```

The fixture restates FC's text token for token (namespace `Erdos357`, FC's `open Filter Asymptotics`),
checks the main steps and the instances `f 100 ≥ 18` and `f 10000 ≥ 198`, and pins the axioms to
`[propext, Classical.choice, Quot.sound]`. It prints nothing on success.

Not covered: the other #357 variants (`hegyvari`, `infinite_set_lower_density`) and the main question.
