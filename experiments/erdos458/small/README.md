# Erdős #458 for k ≤ 166

FC `erdos_458` (`FormalConjectures/ErdosProblems/458.lean`, line 41) asks whether
`lcm(1, …, p_{k+1} − 1) < p_k · lcm(1, …, p_k)` for every `k`, where `p_k = Nat.nth Prime k`
(so `p_0 = 2`).

## Lean-checked

`ErdosSwarm/Erdos458Small.lean`, theorem `erdos_458_le_166`: the FC statement with the extra
hypothesis `k ≤ 166`. These cases cover every pair of consecutive primes `p < q` with `q < 1000`
(`p_167 = 997`). There is no `native_decide`, and the axioms are `propext`, `Classical.choice`
and `Quot.sound`.

- `lcm_upto_eq`: `lcm_upto n = lcmUp n` (a plain recursion).
- `ps_eq`: the literal list of the 168 primes below 1000 equals `(List.range 1000).filter isP`
  (trial division, `isP_iff`), by `decide +kernel`.
- `pairs_ok`: `lcmUp (q − 1) < p * lcmUp p` for each adjacent pair of that list, by
  `decide +kernel`.
- `adj_mem`: in a strictly increasing list, two members with no member strictly between
  them are adjacent.
- `count_998`: `Nat.count Nat.Prime 998 = 168`, so `p_{k+1} < 998` for `k ≤ 166`
  (`Nat.nth_lt_of_lt_count`). `Nat.le_nth_of_lt_nth_succ` shows that `p_k`, `p_{k+1}` are
  consecutive.

The fixture `CheckSmall.lean` restates the FC body token for token, checks it against
`type_of% Erdos458.erdos_458` by `rfl`, applies the theorem with `k ≤ 166` added, and pins the
axioms.

## Computation only (not Lean-checked)

`python3 -I experiments/erdos458/small/check.py ErdosSwarm/Erdos458Small.lean` (standard
library only, about 1 s) does three things:

1. It checks that the Lean list `ps` equals the primes below 1000.
2. It redoes the 167 exact lcm comparisons.
3. Using the ratio `lcm(1..q−1)/lcm(1..p) = ∏ r`, it checks every consecutive pair below
   `10⁶` (`--bound N` to change). Here r runs over the primes with some power `r^a`, `a ≥ 2`,
   in `(p, q)`. One power per `r` follows from Bertrand's `q < 2p`. Every ratio is `< p`, and
   the largest ratio/p is 6/7 at `(7, 11)`.

Heuristic, not proved here: a single such `r` has `r ≤ √q < p`. A failure therefore needs at
least two of them in one prime gap, for example two prime squares, which puts the gap length at
about `4√p` or more. That is far beyond the gaps seen in the range checked.
