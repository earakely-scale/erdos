# Erdős #364 for n ≤ 10⁶

FC `erdos_364` (research open): no three consecutive integers are all powerful.
`ErdosSwarm.Erdos364Small.erdos_364_le_1000000` proves it with `n ≤ 1000000` added.

## Lean-checked

- `Erdos364Check.mod_36`: if `n`, `n + 1`, `n + 2` are all powerful, then `n % 36` is 7, 27 or 35
  (no member is 2 mod 4, and the multiple of 3 is a multiple of 9).
- `Erdos364Check.good_sound`: if `good n = true`, the triple is not all powerful. `good` looks for a
  prime 5 ≤ p ≤ 997 dividing one member exactly once, then for a cofactor `s ≤ 2000` of a member
  `m` with `m / s` a prime dividing `m` exactly once. Primality is by trial division inside the
  test, so the list of primes is not trusted.
- `Erdos364BlocksA/B`: ten `decide +kernel` blocks run `good36 q` (the three residues at
  `36 q + r`) for every `q < 27780`. They build in parallel, in 162 s (A) and 205 s (B) on this host.
- `Erdos364Small.erdos_364_le_1000000` combines them. Axioms: propext, Classical.choice,
  Quot.sound. No sorry, admit or native_decide.
- `CheckSmall.lean` restates the FC body by `rfl` against `type_of%`, applies the theorem at 675
  (675 = 3³·5², 676 = 2²·13² are powerful, 677 is prime) and pins the axioms.

## Computation only

- `check.py` (stdlib; `python3 -I check.py ErdosSwarm/Erdos364Check.lean`) re-runs `good` in
  Python, checks the list `ps`, the block ranges and the residue claim, and sieves to 10⁶: no
  powerful triple, and 8 consecutive powerful pairs (8, 288, 675, 9800, 12167, 235224, 332928,
  465124). It raises under `-O`.

## Not covered

`n > 10⁶`, and the stronger FC variant `erdos_364.variants.strong`.
