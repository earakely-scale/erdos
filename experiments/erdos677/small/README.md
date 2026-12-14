# Erdős #677 for `m ≤ 1000`

FC `Erdos677.erdos_677` (research open): for all `m n k` with `k > 0` and `m ≥ n + k`,
`lcmInterval m k ≠ lcmInterval n k`, where `lcmInterval n k = lcm(n + 1, …, n + k)`.

## Lean-checked

`ErdosSwarm/Erdos677Small.lean` (root-imported):

* `erdos_677_le_1000`: the FC statement for every `m ≤ 1000`.
* `erdos_677_iff_gt_1000`: `type_of% @Erdos677.erdos_677` is equivalent to its restriction to
  `m > 1000`.

Method: if `m + j` is prime for some `1 ≤ j ≤ k`, that prime divides `M(m, k)` and no element of
`(n, n + k]` (all are `≤ m`), so only the `k` below the first prime after `m` need checking. For
those, every `n ≤ m − k` is ruled out by `n + 1 ∤ M(m, k)` or by computing `M(n, k)`. Four chunks
checked by `decide +kernel` (no `native_decide`). Fixture: `CheckSmall.lean`.

## Computation (not Lean)

`check.py` is an independent Python check: a brute force over all `m ≤ 150`, `1 ≤ k ≤ m`,
`n ≤ m − k` with no prime shortcut, and the same walk as the Lean checker for `m ≤ 1000`
(3555 `(m, k)` pairs, 1,933,927 triples). Both find no solution. Output: `check_1000.log`
(`python3 check.py 1000 150`, about 5 s).

Nothing here covers `m > 1000`.
