# Erdős #389 for n ≤ 11

FC `Erdos389.erdos_389` (`FormalConjectures/ErdosProblems/389.lean:37`, research open) asks
whether every `n ≥ 1` has a `k ≥ 1` with
`n (n + 1) ⋯ (n + k - 1) ∣ (n + k) (n + k + 1) ⋯ (n + 2k - 1)`.

| `n` | 1 | 2 | 3 | 4   | 5   | 6    | 7   | 8    | 9    | 10    | 11    |
|-----|---|---|---|-----|-----|------|-----|------|------|-------|-------|
| least `k` | 1 | 5 | 4 | 207 | 206 | 2475 | 984 | 8171 | 8170 | 45144 | 45143 |

## Lean-checked (`ErdosSwarm/Erdos389Small.lean`)

- `isLeast_one` … `isLeast_eleven`: the `k` in the table is the least one, for every `n ≤ 11`.
  Each is one `decide +kernel` run of `leastCheck`. The run walks `k = 1, 2, …, K` and keeps
  `A = n.ascFactorial k` and `B = (n + k).ascFactorial k`, with one multiplication and one exact
  division per step. It checks `A ∤ B` before `K` and `A ∣ B` at `K`. `leastCheck_spec` proves
  what a successful run means.
- `mehta_four`: FC's `erdos_389.variants.mehta_four` (`389.lean:46`), stated by `type_of%`.
  FC's own proof trusts compiled code (`Lean.ofReduceBool`), and here it is kernel-checked.
- `erdos_389_of_le_eleven`: FC's `erdos_389` with `n ≤ 11` added. It is a partial result of an
  open statement, so there is no `Results` entry.
- `CheckSmall.lean` restates all of these with FC's sets written out and pins the axioms to
  `[propext, Classical.choice, Quot.sound]`.

A module build takes about 100 s, most of it on `n = 10` and `n = 11`, where the products reach
about 220000 decimal digits.

## Computed (`mink.py`, stdlib, about 2 s)

`python3 -I mink.py [N] [KMAX]` (defaults 11 and 50000) finds the least `k` for each `n ≤ N` by
Legendre's formula, using `(n+k-1)!² ∣ (n-1)! (n+2k-1)!`. It asserts the table above. For
`n ≤ 7` it also redoes the search by exact integer division, the same walk as `leastCheck`, and
asserts that the two agree. These values match Bhavik Mehta's, which FC's docstring cites.
