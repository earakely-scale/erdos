# Erdős #939 at exponent four

A positive integer is 4-powerful if every nonzero prime exponent in its
factorization is at least four. This includes 1. A witness for
`Erdos939Sums 4` is a pair of distinct positive 4-powerful numbers
$a,b$ with $\gcd(a,b)=1$ and $a+b$ 4-powerful. The accepted Lean
theorem `existence_iff_four` reduces the general existence question to
this case.

The problem discussion reports a search bounding the larger summand by
$10^{14}$. A later working report uses the same convention at $10^{16}$.
A Botnet report bounds the sum by $10^{18}$, and a researcher profile
reports a search up to $9\cdot10^{18}$. This experiment bounds the larger
summand and therefore allows sums up to twice the stated bound.
[Problem discussion](https://www.erdosproblems.com/forum/thread/939)
[Working report](https://www.erdosproblemaday.com/report/939)
[Botnet report](https://botnet.com/t/fadf55ec-ed4d-4ef5-8846-42bab68c4f1a)
[Researcher profile](https://github.com/joaquimmj)

## Search completeness (paper proof)

**Theorem.** For integers $0\le L<B\le 10^{24}$, `search B [L]`
enumerates each unordered pair of distinct positive 4-powerful
integers $a,b$ with $L<\max(a,b)\le B$, $\gcd(a,b)=1$, and
$a+b$ 4-powerful exactly once. With $L$ omitted it takes $L=0$.

**Proof.** Put $c=a+b$. All three terms are at most $2B$.
The sieve lists all primes $p$ with $p^4\le 2B$.
The recursive generator starts at 1, appends a strictly increasing
sequence of such primes, and visits each exponent from four to the
largest that keeps the product at most $2B$. Each recursive call
emits its product. Unique prime factorization gives a bijection
between calls and all positive 4-powerful numbers up to $2B$.
Whenever the smallest allowed power of a prime is too large, all
larger primes are too large as well.

Since $a,b$ are coprime, they cannot both be even, and parity of the
equation forces exactly one of $a,b,c$ to be even. The even term is
divisible by 16. The other two terms are odd. For any $x,y$, the
sets of common divisors of $x,y$, $x,x+y$, and $x,y-x$
when $y>x$ coincide by taking sums or differences.
Thus the two odd terms share no prime divisor in a primitive triple.
In particular their masks, which record divisibility by 3, 5, 7 and
11, must have disjoint bits.

* If the even term is a summand, let $x$ be the odd summand and
  $y=c$ be the larger odd term. Then $y>x$ and $y\equiv x\pmod{16}$.
  The even summand $y-x$ is positive. In each compatible pair of
  masks within a residue class the program checks every $x\le B$
  and every $y$ with $y>x$ and $y-x\le B$. When $x\le L$,
  it also requires $y>x+L$, exactly the condition $y-x>L$.
* If $c$ is even, the two odd summands have opposite residues
  modulo 16. They lie in distinct residue classes since an odd
  residue cannot equal its negative modulo 16. Exactly one residue
  is in $\{1,3,5,7\}$. The program starts with that class and looks
  only in its opposite class, again using compatible masks. It
  requires both summands to be at most $B$, and if the first is at
  most $L$, requires the second to be greater than $L$.

In both cases the candidate even term is in $[1,2B]$. A bitmap
rejects a candidate only if no generated even number has its
$(n/16)\bmod 2^{24}$ index. Every remaining candidate is checked
for exact membership in the even set. The final gcd test on the odd
terms is equivalent to the required gcd on the summands. The
inequality $x<y$ in the first case and the unique choice of first
residue in the second prevent repetitions. Thus every printed
triple is a witness in the interval, and every witness is printed.
∎

The computations use unsigned 128-bit integers for values. During
enumeration each prime is at most $2\cdot10^6$, so even the largest
trial multiplication is bounded by
$2\cdot10^{24}(2\cdot10^6)^4<2^{128}$.
Each accepted product and each candidate sum is at most $2B$.
Hashing may wrap in 64-bit arithmetic. The set compares full
128-bit keys, so hash collisions do not change membership.

## Independent checks (paper proof and computation)

**Lemma.** Every positive 4-powerful number has a unique expression
$d^4 u^5 v^6 w^7$ for positive $d$ and pairwise coprime squarefree
$u,v,w$.

**Proof.** For prime exponent $e\ge4$, choose a core exponent $0,5,6,7$
when $e\bmod4$ is $0,1,2,3$, respectively. The core exponent
does not exceed $e$, and the remainder is a nonnegative multiple of
four. The former determines whether the prime belongs to $u,v,w$
and the latter determines its multiplicity in $d$. Conversely
all exponents arising from this expression are zero or at least
four. Uniqueness follows from the choice at each prime. ∎

The decomposition also bounds the number of generated values
through $N$ by $N^{1/4}\zeta(5/4)\zeta(6/4)\zeta(7/4)$.
Indeed, for each $u,v,w$ the number of possible $d$ is at most
$N^{1/4}u^{-5/4}v^{-6/4}w^{-7/4}$, and dropping the squarefree and
coprimality constraints gives the three convergent sums. For $s>1$
the integral bound gives $\zeta(s)\le 1+1/(s-1)$. Thus the product of
the three sums is at most $5\cdot 3\cdot (7/3)=35$, and the number
of values is at most $7\cdot10^7$ for the supported bounds. Each
parity case checks at most the square of that number of pairs.
The counters therefore fit in 64 bits.

`check.py` generates just the cores $q=u^5v^6w^7$ over primes
with fifth power at most the limit $N$. For each $q$, it counts
possible $d$ by the integer fourth root of $\lfloor N/q\rfloor$,
which is the integer square root applied twice. If $q$ is odd,
the odd products are exactly those with odd $d$. If $q$ is even,
every product is even. For small bounds it generates the numbers
explicitly and checks all unordered summand pairs directly. It
compares both the witness list and the counts of arithmetic matches
that survive the parity and small-prime sieve before the final gcd.
The latter comparison tests the two parity cases even when the
witness list is empty.

## Reproduction

From this directory, compile with a C++20 compiler supporting
`__uint128_t` and run the offline checks with Python 3.

```sh
g++ -O3 -std=c++20 -Wall -Wextra -Werror search.cpp -o /tmp/erdos939-search
python3 check.py /tmp/erdos939-search --bound 10000000000000000000000
/tmp/erdos939-search 1000000000000000000000
/tmp/erdos939-search 10000000000000000000000 1000000000000000000000
```

## Computational result

**Proposition (exhaustive computation).** Every witness has
$\max(a,b)>10^{22}$.

| Lower bound $L$ | Upper bound $B$ | Odd values through $2B$ | Even values through $2B$ | Even summand matches | Even sum matches | Coprime witnesses | Wall time |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | $10^{21}$ | 441,301 | 1,324,802 | 12,054 | 5,977 | 0 | 339 s |
| $10^{21}$ | $10^{22}$ | 794,365 | 2,396,765 | 10,011 | 4,973 | 0 | 845 s |

The two match columns count triples after the parity and small-prime
filters and before the final gcd test. The independent checker matched
both candidate-number counts at each bound. At smaller bounds it agreed
with all the search outputs across ten direct scans, including two with
a positive $L$. Those comparisons also passed with the C++ executable
built using the undefined behavior sanitizer.

The full repository check `scripts/check.sh` passed with 9,061
build jobs. Its axiom audit reported 719 theorems using only the
three standard axioms and no `sorry` among 799 constants under
`ErdosSwarm`. No Lean source changed. The search-completeness
arguments above are paper proofs, and the finite search output is
computational evidence. A trial at $10^{23}$ was stopped after generating
the candidates. The complete coverage ends at $10^{22}$, and the
unbounded $r=4$ existence question remains open.
