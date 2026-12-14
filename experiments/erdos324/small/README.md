# Erdős #324, quintic variant, for pairs with b ≤ 200

FC `erdos_324.variants.quintic` (research open) asks whether `(a, b) ↦ a⁵ + b⁵` is injective on
`{(a, b) | a < b}`.

## Lean-checked (`ErdosSwarm/Erdos324Small.lean`)

- `quintic_le_200 : ∀ a b c d : ℕ, a < b → c < d → b ≤ 200 → a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 →
  a = c ∧ b = d`. Only the first pair is bounded; `(c, d)` is arbitrary.
- `quintic_injOn_le_200`: the set form, injectivity on `{(a, b) | a < b ∧ b ≤ 200}`.
- `check_le N`: for any `N`, a proof that `checkPair a b = true` for all `a < b ≤ N` gives the
  statement with `b ≤ N`. The soundness lemmas (`notFifth_sound`, `checkYs_sound`,
  `checkPair_sound`, `checkRange_sound`) do not depend on the bisection guess or the fuel.
- The four chunks `chunk_0 … chunk_3` are checked by `decide +kernel` (no `native_decide`). The
  main theorems use only the axioms `propext` and `Quot.sound`.

Fixture: `lake env lean -DwarningAsError=true experiments/erdos324/small/CheckSmall.lean` (after
the root build). It restates the FC body token for token (`rfl` against `type_of%`), applies both
theorems, evaluates the checker on `(199, 200)` and on `244 = 3⁵ + 1` and `243 = 3⁵`, and pins the
axioms.

## Computation only (not Lean-checked)

`python3 -I experiments/erdos324/small/check.py ErdosSwarm/Erdos324Small.lean [M]` (stdlib)
re-runs the checker in Python, checks that the chunks tile `0 ≤ b ≤ 200` as `pairs_le_200`
splits them, and checks the triple count (67638) stated in the module docstring. It also does a
brute force over all pairs with `b ≤ M` (default 230, which covers every partner, since
`2 · 200⁵ < 230⁵`). With `M = 6000` (18003000 pairs, about 3 GB of memory, 13 s) it finds no two
equal sums.

## Not covered

Collisions where both pairs have `b > 200` are not Lean-checked. The general question is open.
