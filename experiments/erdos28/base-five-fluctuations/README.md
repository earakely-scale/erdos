# Gaussian fluctuations for the base-five additive basis in Erdős #28

Let $F$ be the nonnegative integers whose base-five digits belong to
$\{0,1,3\}$, and let $R(n)=\#\{(a,b)\in F^2:a+b=n\}$. Every digit
from 0 to 4 is a sum of two allowed digits, so $R(n)\ge1$. Write
$\tau=\mathsf{digitLogExponent}(5,\{0,1,3\})$, and use natural logarithms
except in $\log_5 X=\log X/\log 5$. The accepted exponent theorem gives
$\log R(n)/\log n\to\tau$ in natural density. The result below describes
the fluctuations at this exponent. [Lean lower tail](../../../ErdosSwarm/Erdos28DigitLogExponent.lean) · [Lean upper tail](../../../ErdosSwarm/Erdos28DigitLogExponentUpper.lean) · [Exponent certificate](../base-five-exponent/README.md)

**Theorem (proved on paper).** For every real $x$, as the integer
$X\to\infty$,
$$
 \frac1X\#\left\{0\le n<X:
 \frac{\log R(n)-\tau\log X}{\sqrt{\log_5 X}}\le x\right\}
 \longrightarrow \Phi(x/\sigma).
$$
Here $\Phi$ is the standard normal distribution function. If $U_X$ is
uniform on $0,\ldots,X-1$, then
$\operatorname{Var}(\log R(U_X))/\log_5 X\to\sigma^2$. The cycle formula
below and the rational certificate give
$$
             0.158733 < \sigma^2 < 0.159349 .
$$
Each of $R(n)<n^\tau$ and $R(n)>n^\tau$ has natural density $1/2$.
Equality has density zero. The proof concerns this particular additive basis.
Erdős #28 asks about all asymptotic bases of order two. [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/ErdosProblems/28.lean)

## Carries and independent cycles

For a word of $k$ target digits, read from low to high, let $n$ be its
value and $Q=5^k$. With $F_k=F\cap[0,Q)$, let $a,b$ count the
ordered pairs in $F_k^2$ with sums $n,n+Q$, respectively. Thus
$a=R(n)$. The empty word gives $(1,0)$. The five maps for appending
a high digit are Lean-checked in `baseFivePair_succ`. [Carry transitions](../../../ErdosSwarm/Erdos28BaseFiveCarry.lean)

| Digit | New pair |
|---|---|
| 0 | $(a,2b)$ |
| 1 | $(2a+b,a)$ |
| 2 | $(a+2b,b)$ |
| 3 | $(2a+b,0)$ |
| 4 | $(2a+2b,0)$ |

The first coordinate never decreases. The total $V=a+b$ is multiplied
at each step by a factor in $[1,3]$. Immediately after digit 3 or 4
the pair is $(c,0)$. Linearity makes each subsequent pair $c$ times
the pair obtained from $(1,0)$ by those subsequent digits. For
$n<5^k$, $r\in\{3,4\}$, and $m\ge0$ integral, the digits of
$m$ therefore give the exact factorization
$$
 R(n+5^k r+5^{k+1}m)=R(n+5^k r)\,R(m).
$$

Take independent uniform digits. A cycle consists of the digits through
the next 3 or 4, including that last digit. Write $L$ for its length,
$M$ for its first coordinate upon completion from $(1,0)$, and
$Y=\log M$. Successive pairs $(L_i,Y_i)$ are independent with the
same law. Indeed, the probability of any specified sequence of complete
cycle words is $5^{-\sum_i L_i}=\prod_i5^{-L_i}$. With $q=2/5$ and
$\rho=3/5$, $\Pr(L=\ell)=q\rho^{\ell-1}$ for $\ell\ge1$.
In particular $\mathbb E L=1/q$ and $0\le Y\le L\log3$ gives finite
second moments. Define
$$
 \mu=\frac{\mathbb E Y}{\mathbb E L},\qquad
 Z_i=Y_i-\mu L_i,\qquad v=\mathbb E Z_1^2,\qquad
 \sigma^2=qv .
$$
The length-two words $(0,3)$ and $(1,3)$ have multipliers $2$ and
$5$. Both have probability $1/25$, so $v>0$.

Let $U_{5^k}$ consist of the first $k$ digits, with zero padding.
Let $N_k$ count the resets among them, and $B_k$ count the digits
after their last reset, taking $B_k=k$ if there is none. For
$0\le j\le k$, $\Pr(B_k\ge j)=\rho^j$. The scalar factorization gives
$$
 \log R(U_{5^k})=\sum_{i=1}^{N_k}Y_i+H_k,\qquad
             0\le H_k\le B_k\log3.                                  \tag{1}
$$
The last term is the log of the ordinary count of the unfinished word
read from $(1,0)$. The strong law gives both $N_k/k\to q$ and
$\sum_{i=1}^mY_i/m\to\mathbb E Y$ almost surely. The geometric tail
and Borel–Cantelli give $B_k/k\to0$ almost surely. Thus (1) divided by
$k$ tends to $\mu$, also in mean since it lies in $[0,\log3]$.
Its mean is the accepted `digitBlockLogMean` divided by $k$.
The Lean theorem `tendsto_digitBlockLogMean_div` identifies its limit
as $\tau\log 5$. Hence $\mu=\tau\log 5$. [Block log mean and exponent](../../../ErdosSwarm/Erdos28DigitLogExponent.lean) · [Base-five series](../../../ErdosSwarm/Erdos28BaseFiveSeries.lean)

## The normal limit and variance on complete digit blocks

Put $S_m=\sum_{i=1}^m Z_i$, $m_k=\lfloor qk\rfloor$. The ordinary
i.i.d. central limit theorem gives $S_{m_k}/\sqrt k\Rightarrow
\mathcal N(0,qv)$. To justify replacing $m_k$ by $N_k$, fix
$0<\varepsilon<q$, put $d=\lceil\varepsilon k\rceil$, and take
$k$ large enough that $d\le m_k$. The chance of $|N_k-m_k|>d$
tends to zero. For each $\delta>0$, the probability that any of the
next $d$ partial sums, starting at $m_k$, has absolute increment
above $\delta\sqrt k$ is at most $dv/(\delta^2 k)$. The same bound
holds for the preceding $d$ increments, read backwards. This maximal
inequality follows by splitting at the first crossing. On each first-crossing
event the remaining increments have conditional mean zero, so the terminal
second moment $dv$ bounds $\delta^2 k$ times the total crossing probability.
Letting $\varepsilon\downarrow0$ proves
$(S_{N_k}-S_{m_k})/\sqrt k\to0$ in probability. This allows the length
and reward within each cycle to depend on one another. [I.i.d. central limit theorem in the pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Probability/CentralLimitTheorem.lean)

Since $k=\sum_{i\le N_k}L_i+B_k$, equation (1) differs from
$\mu k+S_{N_k}$ by $H_k-\mu B_k$, of absolute value at most
$B_k\log3$. Its second moment is bounded uniformly in $k$.
Slutsky's theorem now gives the displayed normal limit for $X=5^k$.

To identify the actual variance, set $\nu=N_k+1$. For each $i$,
$\{i\le\nu\}$ is determined by the first $i-1$ cycles, since it says
that their total length is at most $k$. Expanding the first and second
moments of the stopped sum, using $\nu\le k+1$, gives
$\mathbb E S_\nu=0$ and $\mathbb E S_\nu^2=v\,\mathbb E\nu
=v(qk+1)$. Each mixed term vanishes by conditioning before its later
increment. The length of the crossing cycle is $L_\nu=B_k+J$, where
$J$ counts the independent future digits through the next reset and
has the same geometric law as $L$. Consequently $L_\nu$ has uniformly
bounded second moment. Subtracting $S_\nu$ from $\log R(U_{5^k})-\mu k$
leaves $H_k-\mu B_k-Z_\nu$, bounded in absolute value by
$(B_k+L_\nu)\log3$. It follows that $\log R(U_{5^k})-\mu k$ has
mean $O(1)$ and $L^2$ norm $\sqrt{v(qk+1)}+O(1)$.
Subtracting the square of its mean from its second moment gives
$\operatorname{Var}(\log R(U_{5^k}))/k\to qv$.

## Arbitrary cutoffs and natural density

Given $X$, put $s=\log_5 X$, $m=\lfloor s\rfloor$,
$h=\lfloor m^{1/4}\rfloor$, and $j=m-h$. Each residue modulo $5^j$
occurs either $\lfloor X/5^j\rfloor$ or $\lceil X/5^j\rceil$ times
below $X$. Thus the total variation distance between $U_X\bmod 5^j$
and a uniform $j$-digit word is at most $5^j/X\le5^{-h}$. Couple
these residues to agree outside an event of this probability by first
assigning them their common mass at each residue.

On agreement let $(a,b)$ be the carry pair of the common low word.
Since its last reset, or since the empty word, at most $B_j$ digits
have multiplied the total by factors at most three while the first
coordinate has never decreased. Therefore $(a+b)/a\le3^{B_j}$.
The remaining high word has at most $h+1$ digits. Hence
$$
 0\le \log R(U_X)-\log R(U_{5^j})\le(h+1+B_j)\log3
 \quad\text{on agreement}.
$$
Use $B_j$ of the uniform word, whose second moment is uniformly
bounded. On disagreement both log counts lie in $[0,(m+1)\log3]$.
The $L^2$ distance of the log counts is consequently
$O(h+1+m5^{-h/2})=o(\sqrt m)$. Since $s-j=O(h+1)$ and $j/s\to1$,
the block limit transfers with centering $\mu s=\tau\log X$ and
scale $\sqrt s$. The same $L^2$ comparison transfers the variance
limit, because the difference of two standard deviations is at most
the $L^2$ distance in any coupling.

For $t\ge0$ the probability that
$\log X-\log\max(1,U_X)>t$ is at most $e^{-t}+1/X$. In the normalized
count we may therefore replace $\tau\log X$ by $\tau\log n$ and
$\sqrt{\log_5 X}$ by $\sqrt{\log_5 n}$, dropping $n=0,1$.
For every $\varepsilon>0$ the upper density of equality is then at most
$\Phi(\varepsilon/\sigma)-\Phi(-\varepsilon/\sigma)$. Letting
$\varepsilon\downarrow0$ gives density zero. Since $\Phi(0)=1/2$,
each strict inequality has density $1/2$.

## Rational enclosure of the cycle variance

The checker sums the complete words of length at most $d=14$, each
with probability $5^{-\ell}$ at length $\ell$. It also enumerates
all still-unfinished words $w\in\{0,1,2\}^d$, each with probability
$5^{-d}$. Write $V_w$ for their total from $(1,0)$. We bound the
unseen part of each cycle uniformly in this incoming state.

For any positive-total state, the one-step gain $\log(V'/V)$ belongs
to $[0,\log3]$. With $\theta=a/V$ and $u=\theta(1-\theta)$, its
conditional mean is $g=\log(2(2+u)(3+4u))/5$, between
$g_-=\log(12)/5$ and $g_+=\log(18)/5$. This follows from the five
multipliers in the carry table. [Lean one-digit bounds](../../../ErdosSwarm/Erdos28BaseFiveCarry.lean)

From an unfinished word, the additional number $J$ of digits through
the reset is geometric with mean $1/q$. Before each of these digits
the event that it is needed depends only on earlier digits. Summing
conditional gains puts the expected remaining log gain in
$[g_-/q,g_+/q]$. Thus the finite complete rewards, together with
$\log V_w+[g_-/q,g_+/q]$ for each unfinished word, enclose
$\mathbb E Y$. The checker intersects the resulting interval for
$\mu=q\mathbb E Y$ with the independently computed interval for
$\tau\log5$ from the accepted depth-ten exponent certificate.
Both bounds use rational arithmetic. [Accepted exponent checker](../base-five-exponent/check.py)

For the second moment let $\delta_i$ denote the next log gain minus
$\mu$, and $B=\sum_{i=1}^J\delta_i$ the remaining centered reward.
The certified mean bounds give $|\delta_i|\le c=3/5$ and
$|\mathbb E[\delta_i\mid\text{past}]|\le 3/50$ while the cycle continues.
Summing the latter bound over the waiting time gives
$|\mathbb EB|\le\eta=(3/50)/q=3/20$ from every such state.
Expand $B^2$. The diagonal sum has expectation at most $c^2/q$.
After step $i<J$, the conditional mean of all later centered increments
through the reset has absolute value at most $\eta$. Thus
$$
       0\le\mathbb EB^2
       \le c^2/q+2c\eta(1/q-1)=117/100 .
$$
The expansion is integrable since $|B|\le cJ$ and
$\mathbb E J^2<\infty$. For $z=\log V_w-\mu d$ the full squared
reward of this cycle has conditional expectation in
$$
 [\,\max(0,z^2-2\eta|z|),\ z^2+2\eta|z|+117/100\,].
$$
These intervals account for the entire unfinished probability
$(3/5)^{14}$. Each completed word contributes
$(\log M-\mu\ell)^2$ with its exact probability. Multiplying the sum
by $q$ gives the enclosure for $\sigma^2$.

**Computational certificate.** The logarithms use the accepted
integer bounds for $\log x$ on $1\le x\le2$, with range reduction
$n=2^e x$. The checker rounds the mean outwards, bounds each squared
centered reward using both endpoints and zero when the interval crosses
zero, and finally rounds the variance outwards at scale $10^6$.
An independent enumeration of ordered digit pairs through width five
checks both carry coordinates for every concatenation of reset cycles
and its final unfinished word. It also reproduces the cycle histograms
through that width. The probability statements above are paper proofs.
The linked Lean modules provide their finite carry and exponent inputs.
External literature was unavailable for this calculation. [Checker](check.py) · [Recorded output](check.log)

From the repository root, the following commands reproduce the certificate
and the project checks with Python 3.10 or later and the pinned Lean toolchain.

~~~sh
python3 -ISB experiments/erdos28/base-five-fluctuations/check.py > /tmp/erdos28-fluctuations.log
diff -u experiments/erdos28/base-five-fluctuations/check.log /tmp/erdos28-fluctuations.log
scripts/check.sh
~~~
