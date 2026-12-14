# Erdős #1094 for `n ≤ 1000`

FC `erdos_1094` (research open) asks whether the set

  {(n, k) | 0 < k, 2k ≤ n, minFac C(n, k) > max(n / k, k)}   (`/` is ℕ division)

is finite. The 14 known exceptions are (7,3), (13,4), (14,4), (23,5), (44,8), (46,10), (47,10),
(47,11), (62,6), (74,10), (94,10), (95,10), (241,16) and (284,28).

## Lean-checked (`ErdosSwarm/Erdos1094Small.lean`)

* `erdos_1094_inter_le_1000`: the FC set intersected with `{p | p.1 ≤ 1000}` is exactly those
  14 pairs.
* `erdos_1094_iff_gt_1000`: so FC `erdos_1094` holds iff the FC set restricted to `n > 1000` is
  finite.

Method: a `decide +kernel` scan over `n ≤ 1000` (four chunks). For each `n` it walks `k = 1, 2, …`
with `2k ≤ n`, keeps `c = C(n, k)` via `C(n, k+1) = C(n, k)(n − k)/(k + 1)`, and checks that some
`d ∈ [2, max(n / k, k)]` divides `c` exactly when `(n, k)` is not in the list. For `c ≥ 2` that is
equivalent to `minFac c ≤ max(n / k, k)` (`minFac_gt_iff`). Axioms: propext, Classical.choice,
Quot.sound. No sorry, admit or native_decide. The module takes about 4–6 min to build.

## Checks

* `CheckSmall.lean` restates the FC body token for token (`rfl` against `type_of%`), applies both
  theorems, evaluates `okPair` on a few pairs, and pins the axioms.
* `python3 -I experiments/erdos1094/small/check.py ErdosSwarm/Erdos1094Small.lean` prints
  ALL PASS (stdlib). It checks chunk coverage and the case split, re-runs the chunks with the
  module's semantics, and recomputes the set independently with `math.comb` and trial division.
  It uses flags rather than asserts, so `-O` checks the same.

## Computation only (not Lean-checked)

`check.py … 3000` finds no further pair with `n ≤ 3000` (`scan_3000.log`, about 2 min).
Nothing here covers `n > 1000` in Lean.
