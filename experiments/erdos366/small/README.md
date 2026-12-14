# Erdős #366 for n ≤ 10⁶

FC `erdos_366` (research open): is there an `n > 0` with `n` 2-full and `n + 1` 3-full?
`ErdosSwarm.Erdos366Small.erdos_366_le_1000000` proves there is none with `n ≤ 1000000`, and
`erdos_366_weaker_le_1000000` gives the same bound for FC `erdos_366.variants.weaker` (research
open: two consecutive 3-full numbers), since a 3-full number is 2-full.

## Lean-checked

- `Erdos366Check.mod_216`: if `n` is 2-full and `n + 1` is 3-full, then `n % 216` is one of 39
  residues `rs` (2 and 3 may not divide `n` exactly once, nor `n + 1` once or twice).
- `Erdos366Check.dvd_P20`: a 3-full `0 < m ≤ 1000001` divides `P ^ 20`, `P` the product of the
  primes below 100.
- `Erdos366Check.good_sound`: if `good n = true` and `n ≤ 1000000`, then `n` is not 2-full or
  `n + 1` is not 3-full. `good` tries the `P ^ 20` filter, then a prime 5 ≤ p ≤ 997 dividing `n`
  exactly once or dividing `n + 1` with `p³ ∤ n + 1`, then a cofactor `s ≤ 2000` of `n` or `n + 1`
  leaving such a prime. Primality is by trial division inside the test, so the list of primes is
  not trusted.
- `Erdos366Small.block`: one `decide +kernel` runs `good` on `216 q + r` for every `q < 4630` and
  `r ∈ rs` (180569 values of `n > 0`). The module builds in about 45 s on this host.
- `erdos_366_le_1000000` and `erdos_366_weaker_le_1000000` combine them. Axioms: propext,
  Classical.choice, Quot.sound. No sorry, admit or native_decide.
- `CheckSmall.lean` restates both FC bodies by `rfl` against `type_of%`, applies the theorems,
  runs the checker at 35936 (needs the cofactor phase, `s = 32`), 12167 and 1000001, and pins
  the axioms.

## Computation only

- `check.py` (stdlib; `python3 -I check.py ErdosSwarm/Erdos366Check.lean`) checks `ps` and `P`,
  re-derives `rs` from 2- and 3-adic valuations, checks the block range, re-runs `good` on every
  tested `n` (166028 settled by the filter, 14492 by phase 1, 49 by phase 2, largest `s = 288` at
  `n = 912672`), and sieves to 10⁶ + 1: 306 3-full numbers in `(1, 10⁶ + 1]`, all dividing `P ^ 20`;
  no `n ≤ 10⁶` with `n` 2-full and `n + 1` 3-full, and no two consecutive 3-full numbers. It raises
  under `-O`.

## Not covered

`n > 10⁶`.
