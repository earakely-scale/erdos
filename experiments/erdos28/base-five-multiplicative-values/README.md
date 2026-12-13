# Multiplicative functions of the base-five representation count in Erdős #28

Let $F$ consist of the nonnegative integers whose base-five digits lie in
$\{0,1,3\}$, and let $R(n)$ be the number of **ordered** pairs in $F^2$ with
sum $n$. Every digit from 0 through 4 is a sum of two allowed digits, so
$F+F$ contains every nonnegative integer and $R(n)\ge1$. For this additive
basis, the prime exponents in $R(n)$ have the following distribution.

**Theorem (proved on paper).** Let $f$ be a surjective completely multiplicative
map from the positive integers to a finite abelian group $G$ of order $s$.
For all integers $H\ge0$, $N\ge1$ and all $g\in G$,
$$
 \left|\#\{H\le n<H+N:f(R(n))=g\}-\frac Ns\right|
 \le C_f N^{1-\delta_f}.
$$
For each $g$ choose a positive $m_g$ with $f(m_g)=g$. Set
$$
 M=\max_g m_g,\qquad L=2\lfloor\log_2(2M-1)\rfloor+4,\qquad
 Q=5^L,\qquad A=Q-s .
$$
One may take $\delta_f=1-\log_Q A>0$ and $C_f=2(Q-1)A/(A-1)$.
In particular, the proportions tend to $1/s$ uniformly in the starting point
$H$. For $s=1$ the discrepancy is identically zero.

**Corollaries (proved on paper).** For distinct primes $p_1,\ldots,p_d$
and integer periods $h_i\ge1$, take
$f(m)=(v_{p_i}(m)\bmod h_i)_i$. The integers
$\prod_i p_i^{e_i}$, $0\le e_i<h_i$, represent all elements of
$\prod_i\mathbb Z/h_i\mathbb Z$. Thus each joint residue vector has limiting
proportion $1/\prod_i h_i$, with the stated error using $M=\prod_i p_i^{h_i-1}$.
In particular, each parity of $v_2(R(n))$ has density $1/2$. The accepted
divisibility theorem also gives density one for $v_2(R(n))\ge j$ at every
fixed $j$. [Lean divisibility theorem](../../../ErdosSwarm/Erdos28BaseFiveDivisibility.lean)

For the Liouville function $\lambda(m)=(-1)^{\Omega(m)}$, where $\Omega$
counts prime factors with multiplicity, a two-digit construction below gives
the explicit bounds
$$
 \left|\sum_{u25^k\le n<(u+1)25^k}\lambda(R(n))\right|\le17^k,\qquad
 \left|\sum_{H\le n<H+N}\lambda(R(n))\right|\le51N^{\log_{25}17}
$$
for all integers $u,k,H\ge0$ and $N\ge1$. Both signs therefore have uniform
limiting proportion $1/2$.

## Replacing a block inside a target

Write digit words from low to high. For the low $k$ digits of a target,
with value $x<5^k$, let $a,b$ count the ordered pairs from
$(F\cap[0,5^k))^2$ with sums $x,x+5^k$, respectively. The empty word
gives $(1,0)$, and $a=R(x)$ since every summand is at most $x$.
Appending a digit $r$ gives the following pair. These transitions and
their iteration are Lean-checked in `baseFivePair_succ` and
`baseFivePair_append_word`. [Carry table](../../../ErdosSwarm/Erdos28BaseFiveCarry.lean) · [Word iteration](../../../ErdosSwarm/Erdos28BaseFiveModuli.lean)

| $r$ | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| New pair | $(a,2b)$ | $(2a+b,a)$ | $(a+2b,b)$ | $(2a+b,0)$ | $(2a+2b,0)$ |

Indeed, the one-digit ordered sum counts $d_0,\ldots,d_6$ are
$1,2,1,2,2,0,1$, with $d_i=0$ elsewhere. The two new counts are
$ad_r+bd_{r-1}$ and $ad_{r+5}+bd_{r+4}$. Every transition is linear.
Consequently, if a middle word produces $(c,0)$, the remaining high digits
of value $t$ give final count $cR(t)$, including $t=0$. The ordinary-count
factorization at digits 3 and 4 is Lean-checked in
`sumRep_baseFive_mul_of_reset`. [Reset factorization](../../../ErdosSwarm/Erdos28BaseFiveReset.lean)

For each $1\le m\le M$ we need a word of the same width $L$ with transfer
$$
                     (a,b)\longmapsto(8m(2a+b),0).
$$
Start with the accepted `baseFiveShortWord` for $t=2m$. Here is the finite
calculation. Set $e=\lfloor\log_2(t-1)\rfloor$ and $j=t-1-2^e$. The
initial digits $3,1$ give $(2c,c)$ with $c=2a+b$. Read the $e$ bits of
$j$ from low to high, appending a digit 2 if the bit is one and then
appending a digit 0 for either bit. At bit $i$ the overflow is $2^ic$,
so these digits give $(2c+2jc,2^ec)$. The final digits $0,4$ give
$(4(1+j+2^e)c,0)=(4tc,0)$. At most $2e+4\le L$ digits have been used.
Append zeros to width $L$, since digit 0 fixes $(4tc,0)$.
For the short word padded to its own width $2e+4$, the transfer and length
are Lean-checked in `foldl_baseFiveShortWord` and `length_baseFiveShortWord`.
[Short-word construction](../../../ErdosSwarm/Erdos28BaseFiveShortWord.lean)

Denote the resulting block by $W_m$. Evaluating it at $(1,0)$ gives
ordinary count $16m$, so distinct $m$ give distinct base-$Q$ digits.
Every $W_m$ has lowest digit 3, whence $s\le Q/5$ and $A=Q-s>1$.
Fix all digits outside one such block. The low digits determine $(a,b)$
with $a\ge1$, and the high digits determine $t$. Inserting $W_{m_g}$
gives the ordinary count $8(2a+b)R(t)m_g$. Its $f$-value runs once
through $G$ as $g$ varies, since multiplication by the fixed group
element $f(8(2a+b)R(t))$ is a bijection.

## Counting on intervals

On the aligned interval $[uQ^k,(u+1)Q^k)$ the $k$ low base-$Q$ digits
range independently over all words, and the higher digits encode the fixed
integer $u$. Among the $Q^k$ choices, exactly $A^k$ avoid all $s$
representative blocks. For every other choice, mark the **first** such
block from the low end. Fix its position and all the other digits.
Replacing that block by any of the $s$ representatives preserves the
marked position. These sets of $s$ choices partition all the nonavoiding
words, and each set gives every $f$-value once. For a given class $g$,
its discrepancy on the interval equals its count among the avoiding
words minus $A^k/s$. Its absolute value is at most $(1-1/s)A^k$ for
$s\ge2$. This also covers $k=0$.

Partition $[H,H+N)$ into the maximal intervals $[uQ^j,(u+1)Q^j)$ it
contains. These exist because the unit intervals cover it and any two radix
intervals are either disjoint or one contains the other. At a given scale
$j$, the parent of each maximal interval intersects $[H,H+N)$ and extends
past at least one endpoint. There are at most two such parents at that
scale, and each contains at most $Q-1$ children inside the interval.
Thus at most $2(Q-1)$ intervals occur at any scale, all with
$0\le j\le J=\lfloor\log_Q N\rfloor$. Adding their discrepancies gives
$$
 2(Q-1)\sum_{j=0}^J A^j
 \le \frac{2(Q-1)A}{A-1}\,A^J
 \le C_f\,N^{\log_Q A}.
$$
This proves the theorem for every translate and length. Since $1<A<Q$,
the exponent is strictly below one.

## A two-digit bound for the Liouville sign

For $r=3,4$, the first digit $r$ leaves $(c,0)$ with $c>0$.
From this state digits 0 and 2 give $(c,0)$, while digits 3 and 4 give
$(2c,0)$. With $r$ fixed, pair the two-digit words $(r,0)$ with $(r,3)$
and $(r,2)$ with $(r,4)$. Every replacement doubles the final count
with all other digits fixed and reverses its Liouville sign. For example,
using one low digit 1, middle words $(3,0)$ and $(3,3)$, and one high
digit 1 gives $R(141)=10$ and $R(216)=20$.

There are four disjoint pairs among the 25 blocks. Mark the first
block belonging to any pair and swap it with its partner. This involution
cancels the sign sum there. The remaining $17^k$ words on each aligned
length-$25^k$ interval give the first sign bound. The same maximal-interval
sum gives the second bound with $2(25-1)17/(17-1)=51$.

## Finite certificates

A further bound uses the integer transfer matrices of all words of a
given width. For a word $w$, let $c_w$ be the positive gcd of the four
matrix entries, and write its matrix as $c_w P_w$. Within a fixed
$P_w$, group words into disjoint sets containing one word for each value
of $f(c_w)$. For any fixed low and high digits the final count is $c_w$
times the same positive integer within such a set. Marking the first
block in any of these sets and fixing which set it belongs to gives
the same counting proof. With $b$ disjoint sets the number of avoiding
blocks per position is $Q-sb$.

**Computed by exhaustive integer enumeration.** The checker uses both
basis vectors to obtain each matrix and forms as many complete sets as
each primitive matrix permits. It independently checks every matrix using
the ordered sum counts $C(z)$ of two width-$w$ summands. For a block of
value $x$ its rows are $(C(x),C(x-1))$ and $(C(Q+x),C(Q+x-1))$,
where $Q=5^w$ and $C(-1)=0$. [Checker](check.py) · [Recorded output](check.log)

| $f$ | Width in base five | Disjoint complete sets | Avoiding blocks |
|---|---:|---:|---:|
| $\lambda$ | 2 | 4 | 17 of 25 |
| $\lambda$ | 4 | 217 | 191 of 625 |
| $(v_2\bmod2,v_3\bmod2)$ | 4 | 10 | 585 of 625 |

In particular, the finite enumeration and the interval proof give
$|\sum\lambda(R(n))|\le191^k$ on each aligned length-$625^k$ interval.
For the joint parity vector, the discrepancy in each of the four class
counts there is at most $3\cdot585^k/4$.

Independently of the carry recursion, the checker enumerates all
$3^{14}=4{,}782{,}969$ ordered pairs of seven-digit summands. It compares
both coordinates for all $78{,}125$ low targets, tests the block
replacements at every possible position among these seven digits, and
checks that the nonavoiding words have equal class counts on every
complete aligned interval at the tested widths. It also checks the integer
cover bounds for 9,408 translated intervals. A separate recursion on the
two summands' low digits checks length-3,143 intervals straddling $5^{40}$
and $314159\cdot 5^{25}$, giving sign sums 3 and 7. The general distribution and
the two-digit sign bound are proved on paper. External literature for this
Erdős #28 calculation was unavailable in the offline workspace.

From the repository root, run

~~~sh
python3 -ISB experiments/erdos28/base-five-multiplicative-values/check.py > /tmp/erdos28-multiplicative.log
diff -u experiments/erdos28/base-five-multiplicative-values/check.log /tmp/erdos28-multiplicative.log
scripts/check.sh
~~~
