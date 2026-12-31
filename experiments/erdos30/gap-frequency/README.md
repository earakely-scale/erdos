# A subsequence bound from the frequencies of cyclic gaps

For $h(N)$ the maximum size of a Sidon subset of $[1,N]$, we obtain

$$h(N) > \sqrt N + 139/100 \qquad\text{for infinitely many }N.$$

This is a proof draft with a finite integer calculation for Erdős #30. The general
argument below is on paper. The coefficient estimate uses `check.cpp`.
The repository's Lean proofs cover the Singer construction, cyclic gaps and the
cut. The new estimate has no Lean verification. The error term in #30 remains open.
I could not check the wider literature offline and make no claim of priority.

## From dilations to inequalities

Let $q=3^r$ with $r$ a positive multiple of $70!$, $k=q+1$, and
$m=q^2+q+1=k^2-k+1$. For each prime $p\le71$ other than 3, Fermat's theorem
gives $q\equiv1\bmod p$, so $m\equiv3\bmod p$. Also $m\equiv1\bmod 3$.
Thus every positive 71-smooth integer (all prime divisors at most 71) is a unit
modulo $m$.

Use a Singer Sidon set $S$ of size $k$ in $\mathbb Z/m\mathbb Z$. See
[the Lean construction](../../../ErdosSwarm/Singer.lean) and the Singer covering
lemma in Bailleul and Riblet, [arXiv:2605.03181](https://arxiv.org/abs/2605.03181).
Multiplication by a unit is an additive automorphism. Each unit dilate $uS$ is Sidon and has $k$ distinct positive cyclic gaps summing
to $m$. Indeed, equal nonzero directed differences imply equal ordered pairs.
See [the gap lemmas](../../../ErdosSwarm/Erdos30CyclicGap.lean) and the earlier
[doubling argument](../../../ErdosSwarm/Erdos30DoubleSinger.lean).

Let $f(d)$ be the fraction of units $u$ for which $d$ is a gap of $uS$.
Then $0\le f(d)\le1$, $\sum f(d)=k$ and $\sum d f(d)=m$.
For 71-smooth $a$ we have **$f(ad)\le f(d)$**. Indeed, if $auS$ has a gap
$ad$, the preimages in $uS$ of its endpoints differ by $d$ clockwise since
$0<d\le ad<m$ and $a$ is invertible. Any intermediate point at distance
$e$ with $0<e<d$ would map to one at distance $ae<ad$. Now $u\mapsto au$
permutes the units.

## Bounding the first moment

Set $G=89k/50+1$ and $t=47/100$. Suppose along an unbounded subsequence
that every gap in every unit dilate is at most $G$. We bound

$$\frac{m-tGk}{G^2}=\frac1G\sum_{1\le d\le G}(d/G-t)f(d).$$

Replacing each summand by $(d/G-t)_+$ gives a bound tending to
$(1-t)^2/2$. We replace part of this bound by something smaller.

Write $d=nv$ uniquely with $v$ 71-smooth and $n$ coprime to the product $P$
of the primes at most 71. Group together all terms with the same $n$.
Keep the original bound for $n\le G/L$, where $L=600001$. For the others
write $x=n/G\in(1/L,1]$. List the smooth numbers below $L$ in increasing
order as $v_1,\ldots,v_J$, starting with 1, and append the sentinel $v_{J+1}=L$.
On $1/b<x\le1/a$ with $a=v_i,b=v_{i+1}$ the block consists of exactly
$j=1,\ldots,i$. Its contribution before the outer factor $1/G$ is

$$\sum_{j\le i}(v_j x-t)y_j,\qquad y_j=f(nv_j).$$

For this fixed vector $y$ the expression is affine in $x$. At either endpoint
$1/s$, $s=a,b$, scale by $100s$ so the coefficients become $100v_j-47s$.
If $v_h$ is a proper divisor of $v_j$, then $y_j\le y_h$. Hence a positive
coefficient at $j$ can cancel an equal amount of deficit at $h$ in an upper
bound, since $w(y_j-y_h)\le0$ for $w\ge0$. The checker visits positive
coefficients by increasing divisor count, breaking ties by increasing value,
and cancels as much as possible at each proper divisor in decreasing order.
Let $U_i(s)$ be the sum of remaining positive coefficients. This bounds
the scaled expression since $0\le y_j\le1$. No optimality is required.

Interpolate the two bounds $U_i(s)/(100s)$ linearly. They apply to every
admissible vector, using the same prefix of length $i$ at both ends. At an
excluded endpoint we need only the bound from the interval containing it.
The total integral of the chords is

$$B=\sum_i\frac{(b-a)(bU_i(a)+aU_i(b))}{200a^2b^2}.$$

The integral of the original bound on these same blocks is

$$A=\sum_{j=1}^J\int_{1/L}^{1/v_j}(v_jx-t)_+\,dx
=\sum_{j=1}^J\frac{(1-t)^2-(v_j/L-t)_+^2}{2v_j}.$$

For either block bound the sum over eligible $n$, divided by $G$, tends to
its integral times $\rho=\prod_{p\le71,\ p\ {\rm prime}}(1-1/p)$.
Indeed these are fixed piecewise continuous functions with finitely many
pieces. Each reduced residue class modulo the fixed $P$ gives a Riemann sum
of mesh $P/G$ and weight $1/P$. Thus the limsup of the normalized expression
is at most $C=(1-t)^2/2-\rho(A-B)$. The indices $n\le G/L$ need no
separate approximation because the baseline already includes them.

## Exact computation

Run from this directory with GNU C++17.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror check.cpp -o /tmp/gap-frequency-check
/tmp/gap-frequency-check
```

```text
blocks 39400 scale 100000000000
rho_lo 12779768029 raw_lo 108734002111 chords_hi 39020324058
coefficient_hi 5135753661 target 5150000000
```

In units of $10^{-11}$ the checker rounds $\rho$ down after each factor,
each summand in $A$ down and each in $B$ up. It checks the lower bound on
$A-B$ is positive and rounds the saving down once more. The initial
$2809/20000$ is exact at this scale. Thus **$C\le0.05135753661<103/2000$**.

Indices and individual coefficients fit in signed 32 bits ($100L<10^8$).
The sum at an endpoint is at most $100L^2$, within signed 64 bits. The largest
scaled chord numerator including rounding is at most
$200L^4(10^{11}+1)<2^{127}$. The raw numerator is at most $2809L^2 10^{11}$.
Both integrands are bounded by $L$ (each endpoint bound is at most the
prefix length), so both scaled sums are at most $L(10^{11}+1)$, within
signed 64 bits. Products with the scaled density also fit signed 128 bits.

## Cutting at the gap

Dividing the moment bound by $k^2$ after restoring the factors gives

$$1=\lim m/k^2\le t(89/50)+(103/2000)(89/50)^2
=4998863/5000000<1.$$

Consequently for all sufficiently large chosen $q$ some unit dilate has a
gap $g>G$. Starting at its clockwise endpoint puts all $k$ points in an
integer interval of length $N=m+1-g$. Equality of integer sums implies
equality modulo $m$, so the points remain Sidon. Now
$k\le N<k^2-(278/100)k+1<(k-139/100)^2$.
Hence $h(N)\ge k>\sqrt N+139/100$, with $N$ unbounded as required.
