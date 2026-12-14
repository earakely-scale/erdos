# Erdős #398 (Brocard's problem) for n ≤ 2000

`ErdosSwarm/Erdos398Small.lean` proves in Lean that `n! + 1 = m²` with `n ≤ 2000` holds only for
`n = 4, 5, 7` (`sq_iff_of_le`, `erdos_398_inter`). FC's `erdos_398` is `research open`, so this
is a bounded partial result with no Results entry. Much larger ranges have been checked by
computer before, outside Lean (Berndt–Galway, n < 10⁹). This folder only reproduces the
certificate.

**Lean-checked:** everything stated in the module. **Computation (here):** finding the 10
certificate primes. Lean re-checks the certificate in the kernel, so the result doesn't depend on
this script.

## Method

For a prime `q > 2` with `(n! mod q + 1)^((q−1)/2) ≡ −1 (mod q)`, `n! + 1` is a quadratic
non-residue mod `q`, so it is not a square (`not_sq_of_cert`, via Fermat's little theorem).
Since `n! ≡ 0` for `q ≤ n`, the primes must exceed the range. `gen.py` walks through the primes
above 2000 and keeps each one that certifies a still-uncovered `n`.

```
python3 -I experiments/erdos398/small/gen.py 2000
10 [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2083]
```

(0.2 s.) This is the list `qs` in the module. In Lean, `run` makes one pass over `n = 0..2000`,
carrying the residues `n! mod q`, and `run_ok` checks it with one `decide +kernel` (the module
builds in about 11 s).

## Range

The same pass reached n ≤ 3000 (11 primes, about 35 s). At n ≤ 5000 the kernel reports
"deep recursion" unless its limits are raised, which the repository does not allow. The covers for larger
N are small: 12 primes for 5000 and 13 for 10⁴. A chunked kernel check, carrying literal residue
lists between chunks, could extend the range. That is not done here.
