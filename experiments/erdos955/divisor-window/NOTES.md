# A shrinking divisor window around the square root

For an integer $X\ge2$ and $a,b\ge0$, let
$$
 W_X(a,b)=\{1\le n\le X:\ \exists d\mid n,\quad
                  X^{1/2-a}<d\le X^{1/2+b}\}.
$$
Each integer is counted once, however many divisors it has in the window.

**Theorem.** For $0<t\le1/8$,
$$
 \limsup_{X\to\infty}\frac{|W_X(t,t)|}{X}
       \le 157\,t^{1/55}.                                      \tag{1}
$$
In particular, for every $\eta>0$ there is a fixed $0<t<1/8$ such that
$|W_X(t,0)|<\eta X$ for all sufficiently large integers $X$. For every
nonnegative function $t(X)\to0$, $|W_X(t(X),t(X))|/X\to0$.
The one-sided assertion equivalently reads
$$
 \lim_{t\downarrow0}\ \limsup_{X\to\infty}\frac{|W_X(t,0)|}{X}=0 .
$$

Pollack, Pomerance and Thompson discard precisely such a symmetric divisor
window in §2(b) of their proof about aliquot preimages. They cite Ford's
order-of-magnitude estimate for the count of integers with a divisor in a
given interval. We give an elementary proof of the qualitative input, with
the weaker quantitative bound (1). [Pollack, Pomerance and Thompson,
*Divisor-sum fibers*, §2](https://arxiv.org/pdf/1706.03120) ·
[Ford, *The distribution of integers with a divisor in a given interval*,
Theorem 1](https://annals.math.princeton.edu/2008/168-2/p01)

## Prime sums

Write $\pi(u)$ for the number of primes up to $u$ and $\Lambda$ for the
von Mangoldt function. With absolute constants, the following estimates hold for real $u\ge2$.
$$
 \pi(u)\le C\,u/\log u\quad(C=7),\qquad
 A(u):=\sum_{p\le u}\frac{\log p}{p}=\log u+O(1).              \tag{2}
$$
Here and below $p,q$ run over primes.

Put $\vartheta(u)=\sum_{p\le u}\log p$. Each prime in $(k,2k]$
divides $\binom{2k}{k}\le4^k$. Summing over $k=1,2,4,\ldots$ gives
$\vartheta(2^j)\le (2^{j+1}-2)\log2$. Rounding up to a power of two gives
$\vartheta(u)\le4u\log2<3u$. Splitting the primes at $\sqrt u$ gives
$\pi(u)\le\sqrt u+2\vartheta(u)/\log u$. Since
$\max_{u\ge1}(\log u)/\sqrt u=2/\mathrm e<1$, the first estimate follows with $C=7$.
Also
$$
 \psi(u):=\sum_{k\le u}\Lambda(k)
   =\sum_{1\le j\le\log u/\log 2}\vartheta(u^{1/j})
   \ll u+\sqrt u\log u\ll u .
$$
Counting the prime powers in the factorial gives
$\log(\lfloor u\rfloor!)=\sum_{k\le u}\Lambda(k)\lfloor u/k\rfloor$.
After division by $u$, replacing the floors by $u/k$ costs at most
$\psi(u)/u$. The integral bounds for $\sum_{j\le\lfloor u\rfloor}\log j$
give $u^{-1}\log(\lfloor u\rfloor!)=\log u+O(1)$.
The total weight of powers of exponent at least two is bounded by
$\sum_{j\ge2}\log j/[j(j-1)]<\infty$. This proves the second estimate
in (2). The factorial identity also appears in the accepted Lean library.
[Erdos30Chebyshev.lean](../../../ErdosSwarm/Erdos30Chebyshev.lean)

For $2\le Y\le X$, summation by parts now yields
$$
 \begin{aligned}
 \mu(X,Y):=\sum_{Y<p\le X}1/p
   &=\frac{A(X)}{\log X}-\frac{A(Y)}{\log Y}
      +\int_Y^X\frac{A(u)}{u\log^2u}\,du \\
   &=\log\frac{\log X}{\log Y}+O(1/\log Y).
 \end{aligned}                                                  \tag{3}
$$
The last error follows by integrating $1/(u\log^2u)$. In particular, for
fixed $0<\theta<1$ and $Y=X^\theta$, the mean parameter $\mu(X,Y)$
tends to $h=\log(1/\theta)$.

## Three exceptional conditions

Take $n$ uniformly from $1,\ldots,X$. Write
$P_y(n)=\prod_{p\le y}p^{v_p(n)}$ for its part supported on small primes
and $w_y(n)=\#\{p\mid n:p>y\}$ for the number of distinct larger prime factors.

1. For $y\ge2$, counting multiples of $p^j$ gives
   $$
    \mathbb E\log P_y(n)
       =\sum_{p\le y}\log p\sum_{j\ge1}\frac{\lfloor X/p^j\rfloor}{X}
       \le\sum_{p\le y}\frac{\log p}{p-1}=\log y+O(1).
   $$
   The difference from $A(y)$ is bounded by the convergent series after
   (2). Consequently for fixed $\rho,\lambda>0$, Markov's inequality gives
   $\limsup_X\Pr(P_{X^\rho}(n)>X^\lambda)\le\rho/\lambda$.
   This uses the same prime-power count as the accepted smooth-number bound
   and applies to the smooth part of every input. [Erdos955SmoothNumbers.lean](../../../ErdosSwarm/Erdos955SmoothNumbers.lean)

2. With $Y=X^\theta$, $\mu=\mu(X,Y)$, and $z=6/5$, expand
   $z^{w_Y(n)}=\prod_{Y<p\le X}(1+(z-1)\mathbf1_{p\mid n})$.
   For each subset of these primes with product $r$, its simultaneous
   divisibility probability is $\lfloor X/r\rfloor/X\le1/r$.
   All coefficients are positive, so
   $$
    \mathbb E[z^{w_Y(n)}]\le\prod_{Y<p\le X}(1+(z-1)/p)
       \le\exp((z-1)\mu).
   $$
   Markov's inequality at $z^{zh}$ and (3) give
   $$
    \limsup_X\Pr(w_Y(n)>zh)
        \le \exp((z-1-z\log z)h)\le\theta^{1/55}.               \tag{4}
   $$
   Indeed $\log z\ge2(z-1)/(z+1)$ for $z\ge1$, by differentiating
   the difference, which is zero at $1$. At $z=6/5$ this gives
   $z\log z-(z-1)\ge (6/5)(2/11)-1/5=1/55$.

3. The probability that $p^2\mid n$ for some $p>Y$ is at most
   $\sum_{j>\lfloor Y\rfloor}j^{-2}\le1/\lfloor Y\rfloor$.
   This tends to zero at every fixed $\theta>0$. The accepted square-tail
   lemma gives the corresponding finite inequality even for composite square
   bases. [Erdos955SmoothNumbers.lean](../../../ErdosSwarm/Erdos955SmoothNumbers.lean)

## Mark a prime on each side of the divisor

Fix $0<\theta<\gamma<1/8$, $0\le a,b\le1/8$, and set
$$
 Y=X^\theta,\quad Z=X^\gamma,\quad \nu=\theta^{9/10},\quad
 h=\log(1/\theta),\quad \kappa=(6/5)\log 2.
$$
Restrict to $n>X^{3/4}$ with
$$
 P_Z(n)\le X^{1/8},\qquad P_Y(n)\le X^\nu,\qquad
 w_Y(n)\le 6h/5,\qquad p^2\nmid n\text{ for every }p>Y.       \tag{5}
$$
By the preceding bounds and $\lfloor X^{3/4}\rfloor/X\to0$, the
discarded proportion has limsup at most
$$
 8\gamma+\theta^{1/10}+\theta^{1/55}.                           \tag{6}
$$
These conditions are imposed once on $n$ and hold for every divisor
subsequently chosen.

For a divisor $d$ in the window, put $e=n/d$. Then
$d>X^{3/8}$ and $e>X^{1/4-b}\ge X^{1/8}$. Each exceeds
$P_Z(n)$, so there are primes $p\mid d$, $q\mid e$, both $>Z$.
They are distinct and occur to exponent one by (5). Write $n=mpq$ and
$d=puv$, where $u=P_Y(d/p)$. Thus $1\le u\le X^\nu$ and $v$
divides $\prod_{\ell\mid m,\ \ell>Y,\ \ell\ {\rm prime}}\ell$.
For each fixed admissible $m$, this product has
$$
  2^{w_Y(m)}\le2^{6h/5}=\theta^{-\kappa}                      \tag{7}
$$
divisors. In particular they can all be listed before choosing $p,q$.
The possible $p$ for a given $m,v$ satisfy
$$
 p>Z,\qquad X^{1/2-a-\nu}/v<p\le X^{1/2+b}/v.                 \tag{8}
$$
It suffices to count the ordered tuples $(m,v,p,q)$ subject to (7),
(8), $q>Z$, and $mpq\le X$. Every retained input is the product
of a tuple, and each tuple determines one input.

For fixed $m,v,p$, the number of $q$ is at most
$CX/(mp\,\gamma\log X)$ by (2) when $X/(mp)>Z$, and is zero
otherwise. Here $X$ is large enough that $Z\ge2$. In (8) put
$U=\max(Z,X^{1/2-a-\nu}/v)$ and $V=X^{1/2+b}/v$.
If $U\ge V$ the sum over $p$ is empty. When $U<V$, substituting
$\log(V/U)\le(a+b+\nu)\log X$ into the summation-by-parts formula gives
$$
 \sum_{U<p\le V}\frac1p
  =\frac{\pi(V)}V-\frac{\pi(U)}U+\int_U^V\frac{\pi(t)}{t^2}\,dt
  \le\frac C\gamma\left(\frac1{\log X}+a+b+\nu\right).         \tag{9}
$$
In the integral use $\log t\ge\gamma\log X$. Summing first over
$q$, then $p$, then the divisors $v$ in (7), leaves
$\sum_{m\le X}1/m\le1+\log X$. Extending this last sum over all
positive $m\le X$ gives, after division by $X$,
$$
 \frac{\#\{\text{retained inputs in }W_X(a,b)\}}{X}
 \le \frac{C^2}{\gamma^2}\theta^{-\kappa}
       \left(\frac1{\log X}+a+b+\nu\right)
       \frac{1+\log X}{\log X}.                                \tag{10}
$$
All estimates in (8)–(10) are uniform in the divisor, in $m$, and in
the interval endpoints.

## Choice of parameters and the moving window

By (6) and (10), with all parameters held fixed as $X\to\infty$,
$$
 \limsup_X\frac{|W_X(a,b)|}{X}
 \le8\gamma+\theta^{1/10}+\theta^{1/55}
      +C^2\gamma^{-2}\theta^{-\kappa}(a+b+\theta^{9/10}).      \tag{11}
$$
For $0<t<8^{-50}$ take $a=b=\theta=t$ and
$\gamma=t^{1/50}<1/8$. We have $\kappa<21/25$, since the cubic
Taylor lower bound for $\exp(7/10)$ already exceeds $2$. As
$2t+t^{9/10}\le3t^{9/10}$ and
$9/10-21/25-2/50=1/50$, the last term in (11) is at most
$3C^2t^{1/50}$. The four terms are at most $(8+1+1+3\cdot7^2)t^{1/55}$,
which is (1). For $8^{-50}\le t\le1/8$ its right side exceeds one.

Given $\eta>0$, choose $t$ so that (1) bounds the limsup strictly
below $\eta$. Then $|W_X(t,0)|\le |W_X(t,t)|<\eta X$ for all
sufficiently large $X$. Conversely, the one-sided limsup is a nonnegative
nondecreasing function of $t$. Its infimum over $t>0$ equals its right
limit at zero, and the eventual estimate makes the infimum at most every
prescribed $\eta>0$.
For any $t(X)\to0$
with $t(X)\ge0$, eventually $W_X(t(X),t(X))\subseteq W_X(t,t)$.
The normalized moving count is therefore eventually below every $\eta>0$.
In particular this covers the symmetric window of §2(b) with width
$10|\epsilon(X)|$.

For the one-sided application set $D=\lfloor X^{1/2-t}\rfloor$.
Outside $W_X(t,0)$, every divisor of $n$ at most $\lfloor\sqrt X\rfloor$
is at most $D$. This applies both to the maximal unitary
factor in the accepted construction and to the complementary divisor after
moving a full prime power. The symmetric estimate (1) is proved above on paper.
The Lean factorization bounds the cofactor's aliquot sum by $K^2D\tau(e)$.
The fixed-exponent theorem (t-6de91446a2) gives preimage density zero
unconditionally for each fixed target exponent below $1/2$. The Lean theorem
`pollack_pomerance_thompson_bound_of_divisorWindow` uses the one-sided
window estimate as its sole hypothesis to reach the pinned $1/2+o(1)$ bound.
The Lean proof of `divisorWindowHypothesis` gives the one-sided proportion a
majorant tending to at most $41t^{1/37875}$ for $0<t\le 1/8$ and discharges
that hypothesis.
[Maximal factorization](../../../ErdosSwarm/Erdos955MaximalFactor.lean) ·
[Fixed-exponent theorem](../../../ErdosSwarm/Erdos955FixedExponent.lean) ·
[Conditional implication](../../../ErdosSwarm/Erdos955DivisorWindow.lean) ·
[One-sided window and Pollack–Pomerance–Thompson bound](../../../ErdosSwarm/Erdos955DivisorWindowBound.lean)

## Exact finite checks

Run `python3 experiments/erdos955/divisor-window/check.py` from the repository
root. The checker uses integer factorization, rational arithmetic, and
enumeration of multiples. It checks the coefficients in the smooth-part
average, the first and second moments, and the squarefree expansion and upper
bound for the exponential moment in 31 cases. It also checks the square
tail and both rational exponent savings. For each $1\le X\le80$ and
seven rational widths, trial division of each input and independent marking
of multiples agree on every pair $(n,d)$. At $X=64$ and $a=1/6,b=0$,
the interval $(4,8]$ contains a divisor of exactly 31 inputs.
At $X=256$ and $a=1/8,b=0$, the two methods give the same 167 pairs
and 112 distinct inputs. Both lower endpoints are exact integer powers.

For the structural check choose integer cutoffs $Y,Z$, upper bounds
$S,M$ on $P_Y,P_Z$, and a cap on $w_Y$. For an integer window
$(A,B]$, impose $A\ge M$ and $n>MB$, ensuring both $d,e>M$.
The script constructs the tuple cover independently by looping over $m,v$,
then the primes $p>Z$ with $A<pvS$ and $pv\le B$, then $q>Z$
up to $\lfloor X/(mp)\rfloor$. Every good divisor pair from the direct
enumeration supplies a tuple. At $n=2310$, the divisors $42$ and $55$
give $(m,v,p,q)=(30,3,7,11)$ and $(30,5,11,7)$, respectively. The
first factorization has $u=2$ and the second has $u=1$.
The final column counts ordered tuples with
multiplicity. [Exact checker](check.py)

| $X$ | $(A,B]$ | All window inputs | Good divisor pairs | Good inputs | Marked tuples |
|---:|:---|---:|---:|---:|---:|
| 256 | $(8,16]$ | 112 | 33 | 22 | 90 |
| 3,025 | $(35,55]$ | 934 | 213 | 148 | 1,521 |
| 4,096 | $(40,64]$ | 1,294 | 392 | 300 | 1,489 |
| 10,000 | $(85,115]$ | 2,343 | 657 | 544 | 3,859 |
| 16,384 | $(118,128]$ | 1,242 | 256 | 248 | 7,906 |
