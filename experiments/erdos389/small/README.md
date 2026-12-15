# Erdős #389 for n ≤ 11

FC `Erdos389.erdos_389` (`FormalConjectures/ErdosProblems/389.lean:37`, research open) asks
whether every `n ≥ 1` has a `k ≥ 1` with
`n (n + 1) ⋯ (n + k - 1) ∣ (n + k) (n + k + 1) ⋯ (n + 2k - 1)`.

| `n` | 1 | 2 | 3 | 4   | 5   | 6    | 7   | 8    | 9    | 10    | 11    |
|-----|---|---|---|-----|-----|------|-----|------|------|-------|-------|
| least `k` | 1 | 5 | 4 | 207 | 206 | 2475 | 984 | 8171 | 8170 | 45144 | 45143 |

## Lean-checked (`ErdosSwarm/Erdos389Small.lean`)

- `isLeast_one` … `isLeast_eleven`: the `k` in the table is the least one, for every `n ≤ 11`.
  Each comes from a walk `walk_one` … `walk_eleven` in `ErdosSwarm/Erdos389SmallWalk.lean`. A walk
  goes through `k = 1, 2, …, K` and keeps `A = n.ascFactorial k` and `B = (n + k).ascFactorial k`,
  with one multiplication and one exact division per step. It checks `A ∤ B` before `K` and
  `A ∣ B` at `K`. `leastCheck_spec` and `noDivRun_spec` prove what a successful run means.
- `mehta_four`: FC's `erdos_389.variants.mehta_four` (`389.lean:46`), stated by `type_of%`.
  FC's own proof trusts compiled code (`Lean.ofReduceBool`), and here it is kernel-checked.
- `erdos_389_of_le_eleven`: FC's `erdos_389` with `n ≤ 11` added. It is a partial result of an
  open statement, so there is no `Results` entry.
- `CheckSmall.lean` restates all of these with FC's sets written out and pins the axioms to
  `[propext, Classical.choice, Quot.sound]`.

## Build memory

The walks are cut into `decide +kernel` runs of at most 1500 steps, one theorem per run, and
`set_option Elab.async false` makes the kernel check them one at a time. A run starting at `k`
gets its `A` and `B` from the balanced product `tprod` (`tprod_eq`), so no run depends on the one
before it. `tprod` and its leaves `lprod` are written with `Nat.rec`, which the kernel unfolds
about three times faster than the `brecOn` code of a pattern-matching definition such as
`Nat.ascFactorial` (0.67 s against 1.9 s for a product of 43001 factors). One `decide +kernel` run over a whole walk
keeps every intermediate number in the kernel's cache. For `n = 10` the products reach about
220000 decimal digits, and the old single-run module peaked at 17.9 GB. The walk module imports
only `Mathlib.Data.Nat.Factorial.Basic`. `python3 gen_walk.py OUT` regenerates it byte for byte
(`cmp OUT ErdosSwarm/Erdos389SmallWalk.lean`). Measurements (cold `/usr/bin/time -v lake env
lean <file>`, cwd = clone, 4 CPUs at load ~13, 2026-12-15; details in the task summary of t-005f86bfe3):

| file | imports | max RSS kB | import-only baseline kB | above baseline |
|---|---|---|---|---|
| `Erdos389SmallWalk.lean` (new) | `Mathlib.Data.Nat.Factorial.Basic` | 2,282,972 | 1,431,884 | 0.85 GB |
| `Erdos389Small.lean` (after) | FC `«389»`, `Erdos389SmallWalk` | 6,968,156 | 6,946,460 | 0.02 GB |
| `Erdos389Small.lean` (before, founder, main 220d18b) | FC `«389»` | 17,854,516 | 6,917,784 | 10.9 GB |

The walk module takes about 190 s of user time (306 s inside a full `scripts/check.sh` at load
~13); the old module took about 127 s.

## Computed (`mink.py`, stdlib, about 2 s)

`python3 -I mink.py [N] [KMAX]` (defaults 11 and 50000) finds the least `k` for each `n ≤ N` by
Legendre's formula, using `(n+k-1)!² ∣ (n-1)! (n+2k-1)!`. It asserts the table above. For
`n ≤ 7` it also redoes the search by exact integer division, the same walk as `leastCheck`, and
asserts that the two agree. These values match Bhavik Mehta's, which FC's docstring cites.
