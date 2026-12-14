# Erdős #1093 (parts.ii) for `n ≤ 1000`

FC `erdos_1093.parts.ii` (research open) asks whether the set

  {(k, n) | 2k ≤ n, deficiency n k > 1, every prime factor of C(n, k) is > k}

is finite. Here `deficiency n k` counts the `i < k` with `n − i` k-smooth (FC:
`n - i ∈ Nat.smoothNumbers (k + 1)`). Note the FC pairs are `(k, n)`, with `k` first.

## Lean-checked (`ErdosSwarm/Erdos1093Small.lean`)

* `erdos_1093_parts_ii_inter_le_1000`: the FC set intersected with `{x | x.2 ≤ 1000}` is exactly
  (8, 44), (10, 46), (10, 47), (11, 47), (10, 74), (12, 174), (14, 239), (16, 241), (28, 284).
* `erdos_1093_parts_ii_iff_gt_1000`: so FC `erdos_1093.parts.ii` holds iff the FC set restricted
  to `n > 1000` is finite.

Method: for `m ≠ 0`, `m` is k-smooth iff `m ∣ (k!)^m` (`smooth_iff_dvd`, via factorizations and
`v_p(m) < m`), so `deficiency` equals the computable `defB` (`deficiency_eq`). For `c ≥ 2`,
"every prime factor of `c` exceeds `k`" is `small c k = false`, with `small` and `minFac_gt_iff`
reused from the accepted `Erdos1094Small`. `k ≤ 1` is excluded by `deficiency_le`
(`deficiency n k ≤ k`). A `decide +kernel` scan over `n ≤ 1000` (four chunks) walks
`k = 2, 3, …` with `2k ≤ n`, keeps `c = C(n, k)` via `C(n, k+1) = C(n, k)(n − k)/(k + 1)`, and
checks that `(k, n)` is in the FC set exactly when it is in `hits`. Axioms: propext,
Classical.choice, Quot.sound. No sorry, admit or native_decide. The chunks take about 1–2 min
each.

## Checks

* `CheckSmall.lean` restates the FC body token for token (`rfl` against `type_of%`), applies both
  theorems, evaluates `defB`, `small` and `okPair` on (8, 44), (7, 44) and a wrong `C(44, 8)`,
  checks `deficiency 44 8 = 2`, and pins the axioms.
* `python3 -I experiments/erdos1093/small/check.py ErdosSwarm/Erdos1093Small.lean` prints
  ALL PASS (stdlib, about 1 s). It checks chunk coverage and the case split, re-runs the chunks
  with the module's semantics, and recomputes the set independently over all `k ≥ 0` with
  Kummer carries (for `p ∣ C(n, k)`) and trial-division largest prime factors (for smoothness).
  It uses flags rather than asserts, so `-O` checks the same.

## Computation only (not Lean-checked)

`check.py … 10000` (`scan_10000.log`, about 40 s) finds 15 pairs with `n ≤ 10000`: the 9 above
and (27, 1119), (25, 2105), (27, 5179), (33, 6459), (28, 8413), (28, 8414). Nothing here covers
`n > 1000` in Lean.
