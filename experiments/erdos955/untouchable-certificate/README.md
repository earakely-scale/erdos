# A $3/50$ certificate for the untouchable gcd-class sum

Run the following command from the repository root with Python 3. It uses only
the standard library.

```sh
python3 experiments/erdos955/untouchable-certificate/check.py
```

Let $s(d)$ be the sum of the proper positive divisors of $d$. The untouchable
numbers are the natural numbers outside the range of $s$. Fix a positive
integer $M$. For each even divisor $d\mid M$ with $s(d)>d$, task
`t-31a5e2113a` gives the lower bound

$$
b_d=\frac{\varphi(M/d)}{M}\left(1-\frac{d}{s(d)}\right)
$$

for the lower natural density of untouchables $y$ with $\gcd(M,y)=d$. These
classes are disjoint at every cutoff, and the liminf of a finite sum of their
proportions is at least the sum of their liminfs. Consequently $\sum_d b_d$
bounds the lower natural density of all untouchables from below. The Python
certificate verifies the arithmetic input to this finite-sum inequality
(task `t-34626646fb`).

Take $Q=10^9$ and
$M=2^6\cdot3^3\cdot5^2\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31\cdot37\cdot41\cdot43$.
For each prime power $p^a$ in $M$, an exponent $0\le e\le a$ contributes
$p^e$ to $d$, $1+p+\cdots+p^e$ to $\sigma_1(d)$, and $\varphi(p^{a-e})$
to the class size $\varphi(M/d)$. Here $\varphi(1)=1$ and
$\varphi(p^j)=(p-1)p^{j-1}$ for $j>0$. Subtracting $d$ from $\sigma_1(d)$
gives $s(d)$.

Integer division rounds each eligible term down before summation. This gives

$$
\sum_d b_d
\;\ge\;\frac{1}{Q}\sum_d
\left\lfloor\frac{Q\,\varphi(M/d)(s(d)-d)}{M\,s(d)}\right\rfloor
=\frac{60\,126\,877}{10^9}>\frac{3}{50}.
$$

The checker verifies the strict comparison by cross multiplication. For the
first four moduli it also enumerates every residue $0\le y<M$ by $\gcd(M,y)$
and sums the proper divisors of each resulting $d$ by trial division. It
compares every class and independently recomputes the rounded numerator using
exact fractions.

| $M$ | All divisors | Even abundant divisors | Sum of all class sizes | Rounded numerator |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 1 | 0 |
| 12 | 6 | 1 | 12 | 20,833,333 |
| 60 | 12 | 4 | 60 | 31,866,280 |
| 5,040 | 60 | 40 | 5,040 | 50,191,320 |
| 18,839,176,317,604,843,200 | 172,032 | 146,226 | 18,839,176,317,604,843,200 | 60,126,877 |

The Lean theorem `UntouchableCertificate.numerator_eq_sum` identifies the
integer computed from the prime powers with the rounded sum over even
abundant divisors. Its companion `UntouchableCertificate.le_lowerDensity`
bounds the lower natural density from below by that numerator divided by
$Q$. The Lean kernel checks all five numerators in the table. For the final
row, fixing the exponents of 2, 3 and 5 gives $7\cdot4\cdot3=84$ subtotals
of $2^{11}=2048$ divisors each. Lean checks each subtotal against the
factorized sum, adds them to obtain $60\,126\,877$, and proves
`three_div_50_le_lowerDensity_untouchable` using the density inequality.
[Factorized certificate](../../../ErdosSwarm/Erdos955UntouchableCertificate.lean) ·
[Lean proof of $3/50$](../../../ErdosSwarm/Erdos955UntouchableThreeFiftieths.lean)

From the repository root, build the proof and run the fixture that checks the
exported statements and prints their axioms.

```sh
scripts/check.sh
lake env lean experiments/erdos955/CheckUntouchableCertificate.lean
```

With imports already built, running
`lake env lean ErdosSwarm/Erdos955UntouchableThreeFiftieths.lean` on the
two-CPU worker took 82 seconds. The Python checker took 0.82 seconds.
[Root-import fixture](../CheckUntouchableCertificate.lean)

The pinned statement of Erdős #418 attributes $1/48$ to
Banks and Luca, *Nonaliquots and Robbins numbers* (2005), and $0.06$ to
Chen and Zhao, *Nonaliquot numbers* (2011).
[Even-input count](../../../ErdosSwarm/Erdos955EvenAliquotMultiples.lean) ·
[Lean proof of $1/48$](../../../ErdosSwarm/Erdos955Untouchable.lean) ·
[Pinned #418 statement](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/ErdosProblems/418.lean)
