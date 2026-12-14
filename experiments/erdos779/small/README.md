# Erdős #779 for 1 ≤ n ≤ 40 (Lean-checked)

Deaconescu's conjecture (erdosproblems.com/779): with `P = p₀ ⋯ pₙ` the product of the first `n + 1`
primes, there is a prime `p` with `pₙ < p < P` and `P + p` prime. Formal Conjectures `erdos_779`
states it for every `n ≥ 1`. It is open; the FC file notes that it is known for `n ≤ 1000` by computation.

**Lean-checked:** `ErdosSwarm.Erdos779Small.erdos_779_le_40` is the FC statement with the extra
hypothesis `n ≤ 40`. Axioms: propext, Classical.choice, Quot.sound. Nothing else here is claimed.

How the proof works:
- `nth Nat.Prime i` for `i ≤ 40` comes from `Nat.nth_count` with `Nat.count Nat.Prime v` evaluated by `decide +kernel`.
- The primorials `∏ i ∈ range (n + 1), nth Nat.Prime i` are compared with a table by one `decide +kernel`.
- `witnesses` lists one `p` per `n`. Each `p` and each `P + p < 10⁷` is proved prime by `norm_num`. Larger
  `P + p` (up to 71 digits at `n = 40`) use the accepted `ErdosSwarm.PrimeCert.prime_of_lucas`, with
  182 Pratt certificates in all, nested for every factor of `q − 1` above `10⁷`.

The witness is the least prime `p > pₙ` with `P + p` prime, except at n = 31, 32, 34, 35, 37, 38 and 40.
There, `gen.py` skipped primes whose certificate tree needed a factorization that took sympy more than 4 s.
`check.py` prints the least prime and the one used for each of those n.

## Files
- `gen.py N` writes the Lean module (sympy; ~70 s for N = 40). Factorizations run under a 4 s timer, so the
  witnesses it picks depend on machine speed and load. A second run here picked different (equally valid) witnesses
  at n = 37, 38 and 40, so expect a diff in those certificates. Lean checks only the certificates in the committed
  file, and `check.py` rechecks exactly that file.
- `check.py <module>` independently rechecks the committed module with sympy (<1 s). It recomputes `pₙ` and `P`,
  checks every witness, and checks every Pratt certificate: the factorization of `q − 1`, the Lucas conditions,
  and the primality of each factor.
- `CheckSmall.lean`: fixture. It restates the FC statement token for token with `n ≤ 40` added, gives the `n = 40`
  instance (`P₄₀ + 331`), and pins the axioms.

Reproduce: `python3 -I experiments/erdos779/small/check.py ErdosSwarm/Erdos779Small.lean` → `ALL PASS`;
`lake env lean -DwarningAsError=true ErdosSwarm/Erdos779Small.lean` (~50 s) and the fixture.
