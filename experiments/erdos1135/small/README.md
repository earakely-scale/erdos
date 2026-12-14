# Erdős #1135 (the Collatz conjecture) for 0 < n ≤ 10⁶

FC `1135.lean` states the Collatz conjecture as `erdos_1135 : type_of%
CollatzConjecture.collatz_conjecture` (research open), where `Wikipedia/CollatzConjecture.lean`
line 53 reads `∀ n > 0, ∃ m, collatzStep^[m] n = 1` with
`collatzStep n = if Even n then n / 2 else 3 * n + 1`.

## Lean-checked

`ErdosSwarm/Erdos1135Small.lean` (imports only FC):
- `collatz_le_1000000`: `erdos_1135` with `n ≤ 1000000` added.
- `reaches_one_of_drop N`: if every `2 ≤ n ≤ N` has an iterate below `n`, every `0 < n ≤ N`
  reaches 1 (strong induction; iterates of a positive number stay positive). It is stated for
  any `N`, so a larger check can reuse it.

How:
- `step` is `collatzStep` written with `Bool.rec` (`step_eq`), which the kernel evaluates
  quickly.
- `drop_of_mod_four`: even `n ≥ 2` drop below `n` in one step, `n ≡ 1 (mod 4)` in three
  (`(3n + 1) / 4 < n`).
- `drops n f x`: one of `x, step x, …` (first `f` terms) is below `n`; `exists_of_drops` turns
  it into `∃ k, step^[k] x < n`.
- `chunk_0` … `chunk_9` check `drops n 300 n` for every `n ≡ 3 (mod 4)` below 10⁶ in blocks of
  25000 numbers, one `decide +kernel` each; `drops_le` and `drop_le` put the blocks together.

The fixture `CheckSmall.lean` restates the FC body token for token and checks it against
`type_of% Erdos1135.erdos_1135` by `rfl`, applies the theorem (also at n = 27), checks
`collatzStep^[111] 27 = 1` on FC's own function, checks `step` on 27 and 82, shows the fuel is
tight at 626331 (`drops` false with 287 terms, true with 288), and pins the axioms. No
`native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.

The module takes about 4 to 5 minutes to build (all of it the ten kernel blocks).

## Computation only (not Lean-checked)

`python3 -I experiments/erdos1135/small/check.py ErdosSwarm/Erdos1135Small.lean` prints
ALL PASS (stdlib, about 2 s). It checks that the blocks list every n ≡ 3 (mod 4) up to 10⁶
exactly once with one fuel 300, and that the dispatch and theorem statements name the same
bounds. With separate code it checks every stopping time (the largest, 287, is at 626331; the
other residues stop in 1 or 3 steps) and, as a check of the step function, that the most steps
to 1 for n ≤ 10⁶ is 524, from 837799. It fails on a copy with fuel 287 or with a shifted block.

Not covered: n > 10⁶. Computer searches have checked the conjecture much further (to 2⁶⁸ by
Barina, J. Supercomputing 2021); this module only puts the first 10⁶ cases into Lean.
