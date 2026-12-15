# Erdős #373, Surányi's variant, for n ≤ 10000

FC `erdos_373.variants.suranyi` (research open) says the only solution of `n! = a! b!` with
`1 < n`, `1 < a`, `1 < b`, `b ≤ a` and `a + 1 ≠ n` is `(10, 7, 6)`.

## Lean-checked (`ErdosSwarm/Erdos373Suranyi.lean`)

* `erdos_373_suranyi_inter_le_10000`: the FC set ∩ `{x | x.1 ≤ 10000}` = `{(10, 7, 6)}`.
* `erdos_373_suranyi_iff_gt_10000`: FC holds iff the FC set ∩ `{x | 10000 < x.1}` = ∅.

The scan: a solution has `a + 2 ≤ n`. A prime `p` with `a < p ≤ n` divides `n!` but neither `a!`
nor `b!` (`b ≤ a`), so for `n` above a prime `p` only `p ≤ a ≤ n - 2` need checking. For
consecutive primes `p < p'` (trial division) and each `n` with `p < n ≤ p'`, `a` runs down from
`n - 2` to `p` with `Q = n! / a!`, and `b` is carried along (it only moves up, since `Q` grows):
`b` advances while `b! < Q`, then `b! ≠ Q` is checked except at `(10, 7, 6)`. Four chunks, from
the primes `2, 2503, 5003, 7507` up to `10007`, cover `2 < n ≤ 10007`, each `decide +kernel`. The
axioms are `propext`, `Classical.choice` and `Quot.sound`; there is no `native_decide`.

Cost: the module builds in about 1.5 min of CPU at a peak RSS near that of importing Mathlib. The
first version (a prime test and a fresh `b` loop for every `(n, a)`) took about 10 min of CPU,
and one of its four chunks alone peaked at 21.9 GB RSS.

It does not cover `n > 10000`.

## Stdlib checker (`check.py`)

`python3 -I experiments/erdos373/suranyi/check.py ErdosSwarm/Erdos373Suranyi.lean [NCOMP]`

1. no sorry, admit or native_decide outside comments;
2. the chunks chain from `p = 2` to a top `≥ 10000`, and the case split matches the chunk starts;
3. each chunk returns true under the module's semantics (re-implemented in Python);
4. an independent search with no prime stop (log-factorials pick the one candidate `b` for each
   `(n, a)`, checked exactly with integers) finds exactly `{(10, 7, 6)}` for `n ≤ 10000`;
5. optional, computation only: with `NCOMP > 10000`, step 3's chunk also passes from `10007` to
   the first prime `≥ NCOMP`.

## Computation only, not Lean-checked

The same scan in Python finds only `(10, 7, 6)` for `n ≤ 100000` (`check.py … 100000`).
