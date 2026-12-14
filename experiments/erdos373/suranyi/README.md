# Erdős #373, Surányi's variant, for n ≤ 10000

FC `erdos_373.variants.suranyi` (research open) says the only solution of `n! = a! b!` with
`1 < n`, `1 < a`, `1 < b`, `b ≤ a` and `a + 1 ≠ n` is `(10, 7, 6)`.

## Lean-checked (`ErdosSwarm/Erdos373Suranyi.lean`)

* `erdos_373_suranyi_inter_le_10000`: the FC set ∩ `{x | x.1 ≤ 10000}` = `{(10, 7, 6)}`.
* `erdos_373_suranyi_iff_gt_10000`: FC holds iff the FC set ∩ `{x | 10000 < x.1}` = ∅.

The scan: a solution has `a + 2 ≤ n`. For each `n`, `a` runs down from `n - 2` with
`Q = n! / a!`. The walk stops once `a + 1` is prime (trial division), since that prime divides
`n!` but neither `a!` nor `b!` for any smaller `a` (and `b ≤ a`). For each `a` before the stop, a
loop over `b` with `b! ≤ Q` checks that `b! ≠ Q` except at `(10, 7, 6)`. Four chunks of
`n` cover 2..10000, each `decide +kernel`. The axioms are `propext`, `Classical.choice` and
`Quot.sound`; there is no `native_decide`.

It does not cover `n > 10000`.

## Stdlib checker (`check.py`)

`python3 -I experiments/erdos373/suranyi/check.py ErdosSwarm/Erdos373Suranyi.lean [NCOMP]`

1. no sorry, admit or native_decide outside comments;
2. the chunks cover 2..10000 with no gap, and the case split matches the chunk starts;
3. each chunk returns true under the module's semantics (re-implemented in Python);
4. an independent search with no prime stop (log-factorials pick the one candidate `b` for each
   `(n, a)`, checked exactly with integers) finds exactly `{(10, 7, 6)}` for `n ≤ 10000`;
5. optional, computation only: with `NCOMP > 10000`, step 3's scan also passes for
   `10000 < n ≤ NCOMP`.

## Computation only, not Lean-checked

The same scan in Python finds only `(10, 7, 6)` for `n ≤ 100000` (`check.py … 100000`).
