# Shifted representation counts for the base-five basis in Erdős #28

Let $A$ be the nonnegative integers whose base-five digits belong to
$\{0,1,3\}$. Write $R(n)=\#\{(a,b)\in A^2:a+b=n\}$, counting ordered
pairs. Each digit from 0 through 4 is a sum of two allowed digits, so
$R(n)\ge1$. Fix integers $r\ge0$ and $0=h_0\le\cdots\le h_r=D$.
Throughout, $I=[H,H+N)\cap\mathbb Z$ with $H\ge0,\ N\ge1$ integers.

**Joint law (proved on paper).** Let $f$ be a surjective completely
multiplicative function from the positive integers to a finite abelian group
$G$ of order $s$. Extend it to positive rationals by
$\widehat f(a/b)=f(a)f(b)^{-1}$, which is well defined by cross
multiplication. There is a discrete probability measure $\nu$ on positive
rational vectors, given by the series (4) below. To sample the limiting
law of $(f(R(n+h_i)))_{i=0}^r$, draw $\rho$ with law $\nu$, draw
$g$ uniformly from $G$ independently, and return
$(g\widehat f(\rho_i))_{i=0}^r$. Here $\rho_0=1$. In particular,
simultaneously multiplying the coordinates by any element of $G$
preserves the law. The probability of a specified tuple $v\in G^{r+1}$ is

$$
 \pi(v)=\frac1s\,\nu\{\rho:\widehat f(\rho_i)=v_i v_0^{-1}
                                \text{ for all }i\}.                 \tag{1}
$$

Put $B=5^b$, the least power of five at least $\max(1,D)$, and
$\alpha=\log_5 3$. Suppose the one-point count of any $g\in G$ on
an interval of length $m\ge1$ differs from $m/s$ by at most $C m^p$,
where $\alpha<p<1$. Then for every $I$ and $v$,

$$
 \left|\#\{n\in I:(f(R(n+h_i)))_i=v\}-N\pi(v)\right|
 \le \left(10+\frac{4(2^p C+1)}{5^p-3}\right) B^{1-p}N^p .        \tag{2}
$$

**Explicit one-point input (previous paper proof).** For $s\ge2$ choose
one positive integer $m_g$ with $f(m_g)=g$ for each $g$. Take
$M=\max_g m_g,\ L=2\lfloor\log_2(2M-1)\rfloor+4,\ Q=5^L,\ T=Q-s$.
The accepted one-point interval theorem gives
$p=\log_Q T,\ C=2(Q-1)T/(T-1)$. Its $s$ distinct representative
blocks all have code $3\bmod 5$, so $s\le Q/5$. Consequently
$T\ge4\cdot5^{L-1}>3^L$, which gives $5^p>3$ as required in (2).
For $s=1$ the unique tuple occurs at every $n$ and one can take
$C=0,\ p=\log_5 4$. If $D=0$, the law is uniform on the $s$
constant tuples by the one-point theorem. Repeated offsets always give
equal coordinates at those positions. [One-point theorem and constants](../base-five-multiplicative-values/README.md)

**Adjacent signs (paper proof with finite integer certificates).**
For the Liouville function $\lambda(m)=(-1)^{\Omega(m)}$, where
$\Omega$ counts prime factors with multiplicity, put
$s_n=\lambda(R(n))$. There is a constant $c$ such that for every $I$,

$$
 \left|\sum_{n\in I}s_ns_{n+1}-Nc\right|\le22N^\alpha,\qquad
 \frac{73093769}{3662109375}\le c\le
 \frac{15256483}{732421875}.                                       \tag{3}
$$

In particular $0.01995<c<0.02084$. The limiting frequency of equal
adjacent signs is $(1+c)/2$. Each of the two equal-sign patterns has
frequency $(1+c)/4$, and each opposite-sign pattern has frequency
$(1-c)/4$, by (1).

## The distribution of the ratios

**Carry input (Lean-checked).** After $k$ target digits with value $x<5^k$
the state $(a,b')$ counts the sums $x$ and $5^k+x$ by two $k$-digit
summands. Its first coordinate is $R(x)$ because both summands are at
most $x$. Starting at $(1,0)$, appending a digit at the high end
has the following effect.

| Digit | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| New state | $(a,2b')$ | $(2a+b',a)$ | $(a+2b',b')$ | $(2a+b',0)$ | $(2a+2b',0)$ |

In particular, if the top digit of an $\ell$-digit word $u$ is 3 or 4,
then $R(u+5^\ell t)=R(u)R(t)$ for every $t\ge0$. The top digit
clears the second coordinate and subsequent transitions are linear.
The table is the theorem `baseFivePair_succ` and the factorization is
`sumRep_baseFive_mul_of_reset`. [Carry table](../../../ErdosSwarm/Erdos28BaseFiveCarry.lean) · [Reset factorization](../../../ErdosSwarm/Erdos28BaseFiveReset.lean)

**Stopping rule and exact tail (proved on paper).** A cylinder of width
$\ell$ and residue $u$ consists of the integers $u+5^\ell t$ for
$t\ge0$, where $0\le u<5^\ell$. At width $b$ start with all $B$
residues. For a live residue $x$ at width $k\ge b$, read the next
digit $d$, forming $u=x+5^k d$. Stop on this child precisely when
$x+D<5^k$ and $d\in\{3,4\}$. Then every $u+h_i$ has the same
top digit $d$ and lies below $5^{k+1}$. For every choice of the
remaining high part $t$ the reset gives
$R(u+h_i+5^{k+1}t)=R(u+h_i)R(t)$.
For example, with offsets $0,1$, the targets $15+25t$ and $16+25t$
have counts $2R(t)$ and $5R(t)$. This single residue supplies weight
$1/25$ to the ratio $5/2$.

The first stopping cylinders are disjoint. A stop $(\ell,u)$ fixes
the vector of ratios
$\rho(u)=(R(u+h_i)/R(u))_{i=0}^r$ for every integer in its cylinder.
Give that vector the weight of the cylinder, adding weights for repeated
vectors. Thus the promised series is

$$
                 \nu=\sum_{(\ell,u)\ {\rm first\ stop}}
                               5^{-\ell}\,\delta_{\rho(u)} .         \tag{4}
$$

At width $b+j$ exactly $D$ live residues have $x+D\ge B5^j$.
Initially these are the last $D$ residues, including all residues if
$D=B$. The digit 4 preserves the carry and the other four digits clear
it. All five children continue to the next step without stopping.
Each carry-free live residue has three live carry-free children
and two stopping children. Hence the number $S_j$ of carry-free live
residues satisfies $S_0=B-D,\ S_{j+1}=3S_j+4D$. The total number
$E_j$ still live and the number of new stops are therefore

$$
 S_j=(B+D)3^j-2D,\qquad E_j=(B+D)3^j-D,\qquad
 \#\{\text{first stops at width }b+j+1\}=2S_j.                     \tag{5}
$$

The mass missing from (4) through width $b+j$ is exactly
$E_j/(B5^j)\le2(3/5)^j$. It tends to zero, so (4) is a probability
measure. Every partial sum uses finite integer counts. This supplies an
algorithm for (1), given evaluations of $f$ on those integers, with
error at most $E_j/(sB5^j)$ for each tuple.

## Uniformity over translated intervals

**Ratio estimate (proved on paper).** Write
$\rho(n)=(R(n+h_i)/R(n))_{i=0}^r$ for arbitrary $n$. For every
complex function $F$ of these rational vectors with $|F|\le1$,

$$
 \left|\sum_{n\in I}F(\rho(n))-N\int F\,d\nu\right|
                 \le22 B^{1-\alpha} N^\alpha .                     \tag{6}
$$

For $N\ge B$, take $K=\lfloor\log_5 N\rfloor=b+j$.
On any stopped cylinder of width $\ell\le K$, $F$ is constant and
the number of terms in $I$ differs from $N/5^\ell$ by less than one.
There are at most $2B3^j$ such cylinders in total, by summing $2S_i$
in (5) for $i<j$. Each of the $E_j$ live residues modulo $5^K$
occurs at most $\lceil N/5^K\rceil\le5$ times. The observed and
predicted contributions from the tail each have absolute value at most
$5E_j$. The total error is at most
$2B3^j+10E_j\le22B3^j\le22 B^{1-\alpha}N^\alpha$.
For $N<B$ the error is at most $2N$, which also gives (6).
In particular the empirical distribution of the ratios converges in
total variation, uniformly in $H$, by taking event indicators.

**Proof of the joint law.** Fix $g\in G$ and any set $V$ of rational
vectors. Count $n\in I$ with $f(R(n))=g$ and $\rho(n)\in V$.
Take $K=b+j$ as above. A cylinder $(\ell,u)$ with $\rho(u)\in V$
requires exactly $f(R(t))=g f(R(u))^{-1}$ of its remaining high
part $t$. The allowable $t$'s are consecutive nonnegative integers.
Their number $m$ differs from $N/5^\ell$ by less than one, and
$N/5^\ell\ge1$. The one-point bound shows that the cylinder's count
differs from $N/(s5^\ell)$ by at most

$$
             C m^p+1/s\le(2^p C+1)(N/5^\ell)^p .
$$

Cylinders with $\rho(u)\notin V$ contribute zero to both counts.
At width $b+i+1$ there are at most $4B3^i$ stops by (5), so all
the cylinder errors together are at most

$$
 4B(2^p C+1)\left(\frac{N}{5B}\right)^p
        \sum_{i\ge0}\left(\frac3{5^p}\right)^i
       =\frac{4(2^p C+1)}{5^p-3}\,B^{1-p}N^p .
$$

The observed count and its predicted value on the tail both lie in
$[0,5E_j]$, giving at most $5E_j\le10B3^j\le10B^{1-p}N^p$ further
error. For $N<B$ the discrepancy is at most $N\le B^{1-p}N^p$.
This proves (2) for the more general event just counted, with predicted
count $N\nu(V)/s$. Taking $g=v_0$ and $V$ from (1) proves
the joint law, including the asserted independence of the anchor value
and the ratios in the limit.

## Two certificates for the adjacent correlation

**Existence and first enclosure (paper proof with exact counts).** Take
$(h_0,h_1)=(0,1)$ in (6), so $B=1$. The function
$F(\rho)=\widehat\lambda(\rho_1)$ satisfies
$F(\rho(n))=s_ns_{n+1}$, since a sign is its own inverse.
Equation (6) gives the error term in (3), with $c=\int F\,d\nu$.
At depth $k$, let $J_k$ be the signed sum over the residues already
stopped, extending each first stop through all its higher digits. The
remaining $2\cdot3^k-1$ residues give

$$
 \frac{J_k-(2\cdot3^k-1)}{5^k}\le c\le
 \frac{J_k+(2\cdot3^k-1)}{5^k}.                                   \tag{7}
$$

The checker reads $n$ and $n+1$ from the low end with two carry
states and an addition carry $e$, initially 1. When the digit of $n$
is $d$, that of $n+1$ is $(d+e)\bmod5$ and the outgoing carry is
$\lfloor(d+e)/5\rfloor$. If the incoming carry is zero and $d\in\{3,4\}$,
the product of the Liouville signs of the two new first coordinates
gives the contribution at this stop. Every previously stopped residue
has five extensions of the same sign.
At depth 11 this computes $J_{11}=995788$ with $354293$ live residues
among $48828125$, already proving $c>0$.

**Sharper enclosure (paper proof with an independent digit recursion).**
Put $R(-1)=0$. Splitting off the lowest summand digits gives
$R(5t+d)=a_dR(t)+a_{d+5}R(t-1)$, where the ordered one-digit sum
counts for sums 0 through 6 are $1,2,1,2,2,0,1$, and all higher counts
vanish. Thus the five signs $s_{5t+d}$, in increasing digit order, are

$$
       s_t,\quad z_t=\lambda(2R(t)+R(t-1)),\quad s_t,\quad -s_t,\quad -s_t .
$$

In the five adjacent products the two middle terms $-1,+1$ cancel.
The sum for $d=0,\ldots,4$ is $2s_tz_t-s_ts_{t+1}$.
The product $s_tz_t=s_t s_{5t+1}$ itself becomes constant as soon
as a digit of $t$ is 3 or 4. Indeed if $t=u+5^\ell m$ stops at that
digit, both $u$ and $5u+1$ end at the same high reset digit, and
the two counts have the common factor $R(m)$. After $k$ digits
there are $3^k$ unmarked residues. The density of every fixed cylinder
is its weight uniformly over translates, since its count differs from
length times weight by less than one. Truncating and then letting
$k\to\infty$ proves existence of the mean $a$ of $s_tz_t$.
Summing the five-product identity over $0\le t<m$ and passing to the
limit yields $5c=2a-c$, hence $c=a/3$.

The second integer calculation builds each first-reset word of $t$ from
its **most significant** digit. Start at 3 or 4 and append zero or more
digits from $\{0,1,2\}$ at the low end. The starting pairs
$(v,w)=(R(t),R(t-1))$ are $(2,1),(2,2)$. The three possible appends give

$$
           (v,2w),\qquad(2v+w,v),\qquad(v,2v+w),
$$

by the one-digit formula above. Each resulting first-stop word contributes
$\lambda(v)\lambda(2v+w)$. At depth 13 the signed total, including
all extensions of earlier stops, is $74688092$. The $3^{13}=1594323$
unmarked residues among $5^{13}=1220703125$ contribute a number of
absolute value at most $3^{13}/5^{13}$ to $a$. Dividing this enclosure
by three gives exactly the fractions in (3).

## Reproduction

**Adjacent valuation example (computed from (1)).** Take
$f(m)=(v_2(m)\bmod2,v_3(m)\bmod3)$, which attains all six values on
integers $2^i3^j$. For the pattern $f(R(n))=(0,0)$,
$f(R(n+1))=(1,2)$, the compatible first stops account for 561 of the
$5^6$ residues and 1457 residues are still live. Thus its limiting
frequency lies in $[187/31250,\,1009/46875]$. This is less than $1/36$,
the product of the two individual frequencies.

**Computed checks.** The checker enumerates all $3^{14}=4782969$ ordered
pairs of seven-digit summands and matches both carry coordinates for every
one of the $5^7$ target residues. For nine lists of offsets it compares
the cylinder weights through depth six with multiplicities of the exact
rational vectors from these ordered counts. The cases include repeated
offsets and spans at and across powers of five. For $(v_2\bmod2,v_3\bmod3)$
it checks every one of the 36 adjacent-pair weights after a common uniform
shift, and verifies the factorization for three offsets in five translated
intervals. Both sign recursions are compared
with the direct counts at the depths covered by seven summand digits.
The joint law, uniform error estimates and limiting correlation are proved
on paper. The finite numerical enclosures use integer arithmetic. External
literature checking was unavailable offline. [Checker](check.py) · [Recorded output](check.log)

Run from the repository root.

~~~sh
python3 -ISB experiments/erdos28/base-five-shifted-law/check.py > /tmp/erdos28-shifted.log
diff -u experiments/erdos28/base-five-shifted-law/check.log /tmp/erdos28-shifted.log
scripts/check.sh
~~~
