# Erdős #963, small n (Lean-checked)

`ErdosSwarm/Erdos963Small.lean` (namespace `ErdosSwarm.Erdos963`) proves:

- `parts_ii_lt_16 : ∀ n : ℕ, 1 ≤ n → n < 16 → Nat.log 2 n ≤ Erdos963.f n`, which is FC
  `erdos_963.parts.ii` (research open) with `n < 16` added.
- `positive_lt_16`: FC `erdos_963.variants.positive` (research open) for sets with `A.card < 16`.
- `positive_succ_lt_8`: the stronger `⌊log₂ m⌋ + 1` bound for positive sets with `1 ≤ m < 8`.

All three are **Lean-checked** (axioms propext, Classical.choice, Quot.sound; pinned in
`CheckSmall.lean`). Nothing here is computational.

## Proof

- Positive reals (`pos_one`, `pos_two`, `pos_three`): one positive real is dissociated; two
  distinct positive reals are dissociated; positive `a < b < c` are dissociated unless `c = a + b`
  (`dissociated_three`: every other pair of subset sums is separated by a strict inequality).
  From four positive reals take the two smallest `a < b` and two more `c ≠ d`; `c = a + b` and
  `d = a + b` can't both hold.
- All reals (`exists_dissociated`): if `|A| ≥ 2^k` (`k ≤ 3`), then after dropping `0` one sign
  class has at least `2^(k-1)` elements, and negation preserves dissociation
  (Mathlib `addDissociated_neg`).

## Not covered

`n ≥ 16` would need a dissociated 4-subset among any 8 reals of one sign. This module does not
attempt it.

## Check

```
lake env lean -DwarningAsError=true ErdosSwarm/Erdos963Small.lean
lake env lean -DwarningAsError=true experiments/erdos963/small/CheckSmall.lean
scripts/check.sh
```
