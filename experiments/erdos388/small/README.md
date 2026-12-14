# Erdős #388 for `m₂ ≤ 500`

FC `erdos_388` (research open) asks whether the set

  {(m₁, k₁, m₂, k₂) | 3 < k₁, 3 < k₂, m₁ + k₁ ≤ m₂, (m₁ + 1)⋯(m₁ + k₁) = (m₂ + 1)⋯(m₂ + k₂)}

is finite. The one known member is (7, 7, 62, 4): 8⋯14 = 63⋯66 = 17297280.

## Lean-checked (`ErdosSwarm/Erdos388Small.lean`)

* `erdos_388_inter_le_500`: the FC set intersected with `{x | x.2.2.1 ≤ 500}` (that is,
  `m₂ ≤ 500`) is exactly `{(7, 7, 62, 4)}`.
* `erdos_388_iff_gt_500`: so FC `erdos_388` holds iff the FC set restricted to `m₂ > 500` is
  finite.

Method: every left factor `m₁ + i` is at most `m₁ + k₁ ≤ m₂`, so a prime `m₂ + j` in the right
block cannot divide the left side (`not_prime_of_mem`). Hence the right block contains no prime
and `k₂` is below the prime gap after `m₂`. `scanK2` walks `k = 1, 2, …` from `m₂`, stops at the
first prime `m₂ + k` (certified by trial division below 52, `isPrimeSmall_sound`, enough for
`n < 2704`), and calls `checkPair m₂ k₂ V` with `V = (m₂ + 1)⋯(m₂ + k₂)` for each `k₂ ≥ 4` before
it. `checkPair` tries every bottom `m < m₂`: `check` multiplies `m + 1, m + 2, …` until the
product reaches `V` or the block would pass `m₂`, and a product equal to `V` must be the known
solution (`check_sound`, which uses that `j ↦ (m + 1)⋯(m + j)` is increasing). The scan over
`m₂ ≤ 500` runs as four `decide +kernel` chunks (`chunk_0` … `chunk_3`, 562 pairs `(m₂, k₂)`),
joined by `scan_le_500`. Axioms: propext, Classical.choice, Quot.sound. No sorry, admit or
native_decide.

## Checks

* `CheckSmall.lean` restates the FC body token for token (`rfl` against `type_of%`), applies
  both theorems, evaluates 8⋯14 = 63⋯66 = 17297280, derives a corollary (no solution with
  `(m₂, k₂) = (62, 5)`), runs `checkPair` on the hit and on a shifted pair, `isPrimeSmall` on 67
  and 65, `scanK2` at `m₂ = 62`, and pins the axioms.
* `python3 -I experiments/erdos388/small/check.py ErdosSwarm/Erdos388Small.lean` prints ALL PASS
  (stdlib, about 3 s). It reads `known`, the `isPrimeSmall` bounds, the chunks and the case split
  from the Lean file, checks that the chunks cover 0..500 and that the trial-division cap is
  sound, re-runs the chunks with the module's semantics, and recomputes the FC set with
  `m₂ ≤ 500` independently: a table of every product `(m₁ + 1)⋯(m₁ + k₁)` with `k₁ ≥ 4` and
  `m₁ + k₁ ≤ 500`, looked up for every right block with `k₂ ≥ 4` and value at most `m₂!`. That
  check uses neither the prime-gap argument nor the early stop. It uses flags rather than
  asserts, so `-O` checks the same. Mutants caught: a short last chunk, a wrong cut in
  `scan_le_500`, `known` with `m₂ = 61`, and a trial-division cap above (last divisor + 1)².

## Computation only (not Lean-checked)

`check.py … 1000` (`comp_1000.log`, about 40 s, 330 MB) finds only (7, 7, 62, 4) for
`m₂ ≤ 1000`. `collide.py 22` (`collide_22.log`, under 1 s) lists all 348631 distinct products
of at least 4 consecutive integers up to 10²², over every block position: the only two disjoint
blocks with equal products are again 8⋯14 and 63⋯66.

## Not covered

`m₂ > 500` in Lean, and `m₂ > 1000` at all. The FC variants `classification` and `general`
(with factors `a`, `b` and `k₁, k₂ > 2`) are not addressed.
