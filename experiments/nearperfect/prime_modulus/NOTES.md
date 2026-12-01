# Near-perfect cyclic Sidon sets at prime modulus

Let \(k\ge4\), let \(n=k(k-1)+3\) be prime, and put \(t=k-1\). A
near-perfect cyclic Sidon set has \(k\) marks in \(\mathbb Z_n\) and uses
every nonzero ordered difference except one pair \(\pm d\) exactly once.
The [parent notes](../NOTES.md) prove that if such a set exists, then
\(v_q(F_n(t))\) is even for every prime \(q\equiv-1\pmod n\), where
\[
 F_n(T)=1+\sum_{i=1}^{(n-1)/2}S_i(T),\qquad S_0=2,\quad S_1=T,\quad
 S_{i+1}=T S_i-S_{i-1}.
\]
Here every nonzero \(d\) is a unit, so one odd valuation excludes all
missing pairs. The earlier run covered \(q\le200000\). Below are two
paper proofs and exact finite computations.

## Theorem 1. A logarithmic-time valuation test

For a prime \(q\equiv-1\pmod n\) and positive integer \(r\), let \(x\)
denote the class of \(X\) in
\[
 R_r=(\mathbb Z/q^r\mathbb Z)[X]/(X^2-tX+1).
\]
Then \(q^r\mid F_n(t)\) if and only if \(x^n=1\) in \(R_r\).

**Proof.** The quadratic gives \(x^{-1}=t-x\), so induction gives
\(S_i(t)=x^i+x^{-i}\). For \(h=(n-1)/2\), multiplication by \(x^h\)
then gives \(x^h F_n(t)=1+x+\cdots+x^{n-1}\), and hence
\[
 (x-1)x^h F_n(t)=x^n-1.
\]
The factor \(x-1\) is a unit because \((x-1)(x+1-t)=t-2=k-3\) and
\(q\ge n-1>k-3>0\). The scalar ring injects into \(R_r\) by monicity
of the quadratic. This proves the equivalence. The first failed
test at \(r\) returns valuation \(r-1\). The tests terminate since
\(t\ge3\) gives \(S_1>S_0>0\) and
\(S_{i+1}-S_i=(t-2)S_i+(S_i-S_{i-1})>0\) by induction, so
\(F_n(t)>0\). ∎

The code squares a residue \(a+bx\) by reducing \(x^2=tx-1\) and
conditionally multiplies by \(x\) for each binary digit of \(n\).
This takes \(O(\log n)\) ring operations per modulus. Candidate primes
are sieved in blocks in the progression \(2nj-1\), \(j\ge1\).
Every odd prime congruent to \(-1\) modulo \(n\) lies in this progression,
and \(n\ge15\) rules out \(q=2\). For each trial prime \(p\nmid 2n\),
the sieve strikes indices \(j\equiv (2n)^{-1}\pmod p\) from the point
where \(2nj-1\ge p^2\). Every composite in the progression is struck
by its smallest prime factor, which is coprime to \(2n\) and is at
most the square root of the composite. The independent verifier
checks each reported valuation using trial division and the original
linear trace recurrence modulo \(q^{v+1}\).

## Theorem 2. The odd-valuation primes come in even numbers

The number of distinct primes \(q\equiv-1\pmod n\) for which
\(v_q(F_n(k-1))\) is odd is even.

**Proof.** In characteristic \(n\),
\[
 X^h F_n(X+X^{-1})=1+X+\cdots+X^{n-1}
   =(X-1)^{n-1}=X^h(X+X^{-1}-2)^h .
\]
Substitution \(T\mapsto X+X^{-1}\) is injective on polynomials over
\(\mathbb F_n\), since the top power of \(X\) in a substituted
polynomial retains the leading coefficient. Thus
\(F_n(k-1)\equiv(k-3)^h\equiv(k^2)^h\equiv1\pmod n\).
In particular \(n\) does not divide \(F_n(k-1)\).

For any prime divisor \(q\) of \(F_n(k-1)\), take a root \(x\) of
\(X^2-tX+1\) in \(\mathbb F_{q^2}\). The same trace identity gives
\(1+x+\cdots+x^{n-1}=0\). Since \(q\ne n\), this implies \(x\ne1\),
and \(x\) has order \(n\). Frobenius either fixes \(x\) or exchanges
it with the other root \(x^{-1}\). Hence \(q\equiv1\) or \(-1\)
modulo \(n\). Reducing the prime factorization of the positive integer
\(F_n(k-1)\) modulo \(n\) gives a product of signs equal to 1, which
proves the assertion. ∎

One odd-valuation prime therefore implies a second distinct one,
even if the search finds only the first. The aggregate congruence
modulo \(n\) alone cannot establish an exclusion, since it is always
satisfied at these parameters.

**Corollary.** A positive divisor \(B\) of \(F_n(k-1)\) with
\(B\equiv-1\pmod n\) and \(\gcd(B,F_n(k-1)/B)=1\) excludes the set.
Indeed, the prime factorization of \(B\) has at least one prime
\(q\equiv-1\pmod n\) with odd exponent, and coprimality means this
is its full exponent in \(F_n(k-1)\). This certificate can use a
composite divisor and can be checked without factoring it.

## Finite exclusions

For prime \(n\) with \(6\le k\le1000\), the run through \(q=10^9\)
finds 16 exclusions by the parent theorem. It reproduces the
certificates at \(k=8,26,131\) and adds the following relative to the
earlier run. The entries are in [the search log](search_6_1000.log).
Every listed valuation is exactly 1. The verifier checks primality
of \(n\) and \(q\), the congruence, and the exact valuation. The
obstruction in the parent notes then proves nonexistence for each row.

| \(k\) | \(n\) | \(q\) |
|---:|---:|---:|
| 140 | 19463 | 311407 |
| 221 | 48623 | 10988797 |
| 263 | 68909 | 689089 |
| 371 | 137273 | 434606317 |
| 383 | 146309 | 1463089 |
| 473 | 223259 | 22772417 |
| 530 | 280373 | 1682237 |
| 575 | 330053 | 3300529 |
| 593 | 351059 | 2106353 |
| 635 | 402593 | 188413523 |
| 665 | 441563 | 1766251 |
| 698 | 486509 | 685977689 |
| 998 | 995009 | 5970053 |

The scan through \(10^9\) and the [second scan](search_20_60_deep.log)
over \(10^9<q\le10^{11}\) find no certificate for the five previously
unresolved prime moduli through \(k=60\), namely \(k=20,23,35,38,56\).
These five cases remain unresolved here. The task's suggested
\(k=14\) search has a composite modulus and
[Gordon's Section III](https://arxiv.org/html/2408.16721v3#S3) has
already settled that case by exhaustive search.

## Theorem 3. The valuation obstruction misses \(k=11\)

At \(k=11\) the only prime divisor of \(F_{113}(10)\) is congruent to
1 modulo 113. Thus searching arbitrarily far for an odd-valuation prime
congruent to \(-1\) gives no exclusion in this case. The known exclusion
comes from exhaustive search. [Buratti and Stinson, Theorem 2.3](https://arxiv.org/abs/2007.01908)

**Proof.** Compute \(M=F_{113}(10)\) by the trace recurrence. The code
below certifies the complete prime factorization of \(M-1\) by trial
division and multiplication. It then checks that 11 is a unit
modulo \(M\) of order \(M-1\). Indeed, the order divides \(M-1\)
by the first power check, and every proper divisor of \(M-1\) divides
\((M-1)/p\) for some prime \(p\mid M-1\). The subsequent checks rule
out each of those divisors. The group of units therefore has at
least \(M-1\) elements, so every nonzero residue is a unit and \(M\)
is prime. The final check gives its residue modulo 113. ∎

```sh
python3 - <<'PY'
from math import isqrt, prod

previous, current, norm = 2, 10, 1
for _ in range(56):
    norm += current
    previous, current = current, 10 * current - previous
assert norm == 62996145229622574934853694331337604395237530175496063121

factors = {
    2: 4, 3: 3, 5: 1, 7: 3, 13: 1, 29: 1, 83: 1, 113: 1,
    457: 1, 673: 1, 881: 1, 11969: 1, 32117: 1, 46171: 1,
    3627707: 1, 7335673: 1, 187899991: 1,
}
assert all(all(p % d for d in range(2, isqrt(p) + 1)) for p in factors)
assert prod(p**e for p, e in factors.items()) == norm - 1
assert pow(11, norm - 1, norm) == 1
assert all(pow(11, (norm - 1) // p, norm) != 1 for p in factors)
assert norm % 113 == 1
PY
```

## Offline reproduction

From the repository root, run the following with Python 3.8 or later.
The search stops at the first odd valuation for each \(k\). A
`no certificate` line gives the number of candidate primes in that
run's interval, and establishes only the outcome of the bounded test.

```sh
cd experiments/nearperfect/prime_modulus
python3 search.py 6 1000 1000000000 > /tmp/nearperfect-prime-wide.log
diff -u search_6_1000.log /tmp/nearperfect-prime-wide.log
python3 verify.py search_6_1000.log
python3 search.py 20 60 100000000000 --min-prime 1000000001 > /tmp/nearperfect-prime-deep.log
diff -u search_20_60_deep.log /tmp/nearperfect-prime-deep.log
```
