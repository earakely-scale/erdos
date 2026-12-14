# Erdős #406: powers of 2 with restricted base-3 digits, `k ≤ 10000`

FC (`FormalConjectures/ErdosProblems/406.lean`) has two `research open` statements:

* `erdos_406` (line 35): `{ n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1] }.Finite`;
* `erdos_406.variants.one_two` (line 43): `2 ^ 15` is the greatest power of 2 whose base-3
  digits are all `1` or `2`.

## Lean-checked (`ErdosSwarm/Erdos406Small.lean`)

For every exponent `k ≤ 10000`:

* `2 ^ k` has only the base-3 digits `0, 1` exactly when `k ∈ {0, 2, 8}` (`1`, `4 = 11₃`,
  `256 = 100111₃`). So FC's set `∩ Set.Iic (2 ^ 10000) = {1, 4, 256}` (`erdos_406_inter`).
* `2 ^ k` has only the base-3 digits `1, 2` exactly when `k ∈ {0, 1, 2, 3, 4, 15}`. So
  `2 ^ 15` is the greatest element of the `{1, 2}` set `∩ Set.Iic (2 ^ 10000)`
  (`erdos_406_one_two_inter`).

Method: for each `k` other than the exceptions, one `decide +kernel` finds a base-3 digit `2`
(resp. `0`) among the lowest 40 digits of `2 ^ k`. A soundness lemma
(`mem_digits_of_hasDigit`, through `Nat.getD_digits`/`Nat.digits_def'`) turns each hit into
membership in `Nat.digits 3 (2 ^ k)`. Both checks together take about 20 s.

These are bounded partial results: the full statements stay open, so there is no Results entry.

## Computed (`scan.py`, stdlib)

`python3 -I scan.py [K]` finds the lowest digit `2` and the lowest digit `0` of every `2 ^ k`,
`k ≤ K`. For `K = 10000` the first `2` is always at position ≤ 21 and the first `0` at
position ≤ 31, so the Lean walk over 40 digits suffices. For `K = 100000` (under a second)
the exceptions are the same and the positions are ≤ 27 and ≤ 32.

## Why the range stops at `2 ^ 10000`

The kernel computes each `2 ^ k` in full, so the cost grows like `K²`: `K = 10000` takes about
10 s per check, and `K = 20000` about 20 s per check. To go much further, carry
`2 ^ k mod 3 ^ 40` through the range instead, with a lemma that the low digits of `n` and of
`n mod 3 ^ L` agree.
