# Erdős #849: values `a` with exactly `t` solutions `n`, `t ≤ 4`

FC's `Erdos849.erdos_849` (`FormalConjectures/ErdosProblems/849.lean`, line 33,
`research open`) asks whether every `t ≥ 1` is the number of solutions `n` of
`choose n k = a` with `1 ≤ k` and `2 * k ≤ n`, for some `a`.

## Lean-checked (`ErdosSwarm/Erdos849Small.lean`)

* `sols_two`, `sols_six`, `sols_120`, `sols_3003`: the solution sets of `a = 2, 6, 120, 3003`
  are `{2}`, `{4, 6}`, `{10, 16, 120}` and `{14, 15, 78, 3003}`
  (`3003 = C(14, 6) = C(15, 5) = C(78, 2) = C(3003, 1)`).
* `erdos_849_of_le_four`: FC's statement with `t ≤ 4` added.

Method (`mem_iff`): `k = 1` gives `n = a`. For `2 ≤ k ≤ n / 2`, `choose n 2 ≤ choose n k`, so
`n < N` once `a < choose N 2`. `decide +kernel` checks the remaining `n < N` and `k`, with
`choose n k = n.descFactorial k / k !`.

No `a` with five or more solutions is known, so this is a partial result with no `Results`
entry.

## Computed (`count.py`, stdlib)

`python3 -I count.py [B]` (default `B = 10^15`, about 2 s):

1. Brute force over `n ≤ 3003` confirms the four solution sets, and that `t = 1, 2, 3, 4`
   first occur at `a = 2, 6, 120, 3003`.
2. Every `a ≤ B` has at most 4 solutions, and `3003` is the only `a ≤ B` with 4. Each `n` has
   at most one `k ≤ n / 2` (strict increase), `k = 1` gives one `n` and `k = 2` at most one, so
   `t ≥ 4` needs two `n` with a `k ≥ 3` solution. The script lists every `C(n, k) ≤ B` with
   `k ≥ 3` and counts these. This part is computed only, not Lean-checked.
