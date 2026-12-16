# Erdős #775: Moon–Moser, at most `n - log₂ n + O(1)` maximal-clique sizes

`ErdosSwarm/Erdos775MoonMoser.lean` proves FC's `Erdos775.erdos_775.variants.moon_moser`: there
is `C` such that every graph `G` on `Fin n` has `#cliqueSizes G ≤ n - log₂ n + C`. Here
`cliqueSizes G` is FC's set of sizes of the maximal cliques of `G`. The proof gives `C = 3`. It is
exported as `ErdosSwarm.Results.erdos_775_variants_moon_moser` via `type_of%`.

## Proof (Lean-checked)

1. `eq_of_sdiff_eq`: fix a clique `Q`. If two maximal cliques `S₁`, `S₂` satisfy
   `S₁ \ Q = S₂ \ Q`, then `S₁ = S₂`. A vertex `x ∈ S₁ ∩ Q` is adjacent to the vertices of `S₂` in
   `Q` (since `Q` is a clique) and to those outside `Q` (since they lie in `S₁`). So `S₂ ∪ {x}` is
   a clique, and maximality puts `x` in `S₂`.
2. `card_cliqueSizes_le_min`: let `Q` be a maximum clique, `ω = |Q|`. The sizes lie in `[0, ω]`,
   and `S ↦ S \ Q` maps the maximal cliques injectively into the subsets of the `n - ω` vertices
   outside `Q`. So `#cliqueSizes G ≤ min (ω + 1) (2 ^ (n - ω))`.
3. `card_cliqueSizes_le_log`: let `L = ⌊log₂ n⌋` and `r = n - ω`. If `L ≤ r + 1`, then
   `ω + 1 + L ≤ n + 2`. Otherwise `4 · 2 ^ r ≤ 2 ^ L ≤ n` and `4L ≤ 3 · 2 ^ L + 8`
   (`four_mul_le`), so `2 ^ r + L ≤ n + 2`. Either way `#cliqueSizes G + L ≤ n + 2`.
4. `moon_moser`: `log₂ n ≤ L + 1`, which gives `C = 3`.

Lean-checked: the FC statement above, with no extra hypotheses. Out of scope: FC's main
`erdos_775` and `variants.gao` (Gao's theorem for 3-uniform hypergraphs), and
`variants.spencer` (Spencer's construction showing the bound is sharp).

## Check

```
lake env lean -DwarningAsError=true experiments/erdos775/CheckMoonMoser.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text
token for token (namespace `Erdos775`). It replays the last step with `C = 3` from
`card_cliqueSizes_le_log`, checks `card_cliqueSizes_le_min`, and pins the axioms to
`[propext, Classical.choice, Quot.sound]`.
