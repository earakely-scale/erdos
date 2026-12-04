# An explicit upper bound for the guaranteed Sidon subset in Erdős #530

Let $\ell(N)$ be the largest integer $k$ such that every $N$-element set
of real numbers has a Sidon subset of size $k$. A Sidon set determines
the unordered pair of summands, with multiplicity, from its sum. In
particular each of its nonzero ordered differences has a unique ordered
representation, since $a-b=c-d$ gives $a+d=c+b$.

**Theorem.** For every integer $N\ge 2^{1480}$ there is an $N$-element
set $A_N\subseteq\{1,\ldots,2N\}$ for which every Sidon subset has size
strictly less than $(1-\delta_*)\sqrt N$, where

$$
\delta_*=\frac{172383}{2^{164}}>21\cdot 2^{-151}>2^{-147}.
$$

Consequently $\ell(N)<(1-\delta_*)\sqrt N$ in the same range.
The proof is on paper. The accompanying Python 3.10+ program checks the
constants using integers and rational arithmetic. It runs from the
repository root with

    python3 experiments/erdos530/upper-best/constants.py

Shubham Phal and Gemini introduced the proof architecture for this
upper bound. They cover large Sidon subsets of an interval by one-step
extension containers, delete points at random, and bound the drop in
each container's transversal number. Their Theorem 1.1 gives the saving
$2^{-1050004}$ for $N\ge 2^{29400300}$. Below, **PG** refers to their
paper. We use its Lemma 3.2 on sliding windows and its first bound in
Lemma 3.1 on deletion transcripts. We give the estimates with changed
constants in full. [Phal and Gemini, *An Upper Bound Below $\sqrt N$ for Guaranteed Sidon Subsets of $N$-Element Sets*](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

The swarm's stability proof gave container size $(1+3600\tau)\sqrt M$
and an asymptotic saving $2^{-8027}$. We use its short-window variance,
boundary profiles, mixed difference count and one-step containers. A
gap in the interval lets points on both sides share one count. Several
window lengths then test the same missing differences. We keep the
integer multiplicity in this test and use the same variance estimate
for the boundary and the local count. The resulting container
coefficient is below $64.605$. For random deletion we use the exact
entropy form from the re-optimization, which gave $2^{-14501}$ with
the earlier containers. The same deletion estimate with the original
coefficient 3600 already gives $2^{-7229}$ for $N\ge 2^{58138}$, as
computed in §7. The deletion analysis via expectation and Talagrand
gave $2^{-260739}$ in general and a stronger estimate for containers
with Sidon support modulo an integer.
[Stability proof](../upper-stability/NOTES.md) · [Exact transcript estimate](../upper-reopt/NOTES.md) · [Deletion and modular containers](../upper-sidon-deletion/NOTES.md)

## 1. Windows and the numerical inequality

Write $[M]=\{1,\ldots,M\}$, $m=\sqrt M$, $\nu=2^{-32}$, and
$H=68.7$. A numerical search selected the following window parameters,
which we use and check as exact rational numbers. The length
$\lambda_i$ is in units of the integer $U$ defined below.

| $\lambda_i$ | weight $c_i$ | ramp factor $a_i$ |
|---:|---:|---:|
| 68.7 | 4.57 | 0.965 |
| 24.2 | 13.76 | 0.94 |
| 9.65 | 25 | 0.915 |
| 5.43 | 27.56 | 0.905 |
| 2.23 | 48.4 | 0.89 |

Assume throughout the container argument that

$$
0<\tau\le\frac{\nu}{4H},\qquad
m\ge\frac{16}{\nu^2\tau^2},\qquad \tau M\ge\frac{200}{\nu}. \tag{1}
$$

Take a Sidon set $S\subseteq[M]$ of size $k=\lceil(1-\tau)m\rceil$.
Put $U=100\lfloor\tau M/100\rfloor$, $L=\lfloor\nu U\rfloor$,
$h_i=\lambda_i U$ and $h_{\max}=HU$. All the window lengths are
integers. In particular

$$
\frac{\tau M}{1+\nu}\le U\le\tau M,\quad
1\le\nu U/2\le L\le\nu U,\quad
(1-\tau)m\le k\le m,\quad 2h_{\max}+L<M .
$$

Indeed $U>\tau M-100\ge(1-\nu/2)\tau M$ and $\nu U\ge 2$.
Also $\tau m\ge1$. We will use $k/L\le\nu\tau$,
$kM/U^2\le\nu$ and $1/(\tau m)\le\nu$. The first two follow from
$k/L\le 2(1+\nu)/(\nu\tau m)$ and
$kM/U^2\le(1+\nu)^2/(\tau^2m)$ and (1).

For $x\ge0$ put $y_+=\max(y,0)$ and define

$$
\begin{aligned}
w(x)&=\sum_i c_i(1-x/\lambda_i)_+,\\
p(x)&=\sum_i\frac{c_i a_i}{2\lambda_i}(\lambda_i-x)_+^2,\\
g(x)&=\min_{j\ge1,\ j\in\mathbb Z}\bigl(j-1+w(x)/j\bigr).
\end{aligned}
$$

All three functions are nonnegative, decreasing in the weak sense,
and vanish on $[H,\infty)$. For each integer $f\ge0$ the defining
minimum relates $g$ to the off-diagonal count through

$$
g(x) f\ \le\ f(f-1)+w(x). \tag{2}
$$

For $f\ge1$ use $j=f$ in the minimum. The case $f=0$ uses $w\ge0$.
Write $g_0=g(0)$, $p_0=p(0)$, $G=\int_0^H g$,
$G_2=\int_0^H g^2$ and $P_2=\int_0^H p^2$. Define

$$
Q_0=\frac{\nu}{2}\sum_i c_i+
 (1+2\nu)\sum_i c_i\lambda_i+
 \sum_i c_i\lambda_i^2\left(\frac16+\frac{(1-a_i)^2}{3}\right).
$$

For positive parameters $s,r$ the numerical test used below is

$$
\begin{aligned}
A&=(1-2\nu)(G-\nu g_0)-(1+\nu)r g_0-Q_0/s-s>0,\\
A^2&>V_0=(2+2\nu)(1+\nu)
       \left(G_2+\frac{2(P_2+\nu p_0^2)}{s^2}\right). \tag{3}
\end{aligned}
$$

| $s$ | $r$ | interval containing $A$ | interval containing $A^2-V_0$ |
|---:|---:|---:|---:|
| 65.604 | $1/70000$ | $(67.658613,67.658614)$ | $(0.001896,0.001897)$ |
| 67.01 | $1/20$ | $(67.345447,67.345448)$ | $(0.046868,0.046869)$ |

These comparisons can be checked by polynomial integration. On a
segment with $j(j-1)\le w(x)\le j(j+1)$ the minimum is
$j-1+w(x)/j$, as is seen by comparing successive lines. Split first
at the $\lambda_i$ and then where $w(x)=j(j+1)$. A linear function
with endpoint values $u,v$ has mean $(u+v)/2$ and mean square
$(u^2+uv+v^2)/3$. On each original segment $p^2$ has degree at most
four. Its mean is the weighted sum of its values at the endpoints
and quarter points (including the midpoint), with weights
$(7,32,12,32,7)/90$, as direct integration of the five monomials
$1,x,\ldots,x^4$ shows on $[0,1]$. These formulas yield the
enclosures in the table. [Rational calculation](constants.py)

## 2. Short-window variance and weighted missing differences

For a width $h$ and $2-h\le t\le M$ write
$u_h(t)=|S\cap[t,t+h-1]|$. Let $D$ be the positive differences of
$S$. PG Lemma 3.2(i),(ii), valid for every positive integer width,
gives

$$
\sum_t u_h(t)=hk,\qquad
\sum_t u_h(t)^2=hk+h(h-1)-2h q_h,\qquad
q_h=\sum_{\substack{1\le d<h\\d\notin D}}(1-d/h).
\tag{4}
$$

Each point lies in $h$ windows and a pair of positive difference
$d<h$ in $h-d$ windows. Uniqueness of nonzero differences accounts
for the missing terms in (4).

On starts $t\in[2-L,M]$ set $\rho=k/(M+L-1)$ and
$e_t=u_L(t)/L-\rho$. Euclidean norms and inner products below use
these starts. By (4),

$$
\|e\|^2\le 1-\frac{k^2}{M+L-1}+\frac{k}{L}
 \le (2+2\nu)\tau,\qquad \frac{1-2\nu}{m}\le\rho\le\frac{k}{M}. \tag{5}
$$

Indeed $k^2/(M+L-1)\ge (1-\tau)^2/(1+\nu\tau)$ and
$m\rho\ge(1-\tau)/(1+\nu\tau)\ge 1-2\tau$.

**Missing-difference estimate.** There is a nonnegative vector $v$
on the short-window starts for which

$$
Q:=\sum_{d\ge1,\ d\notin D}w(d/U)
 \le \frac{U^2}{M}Q_0+\frac{k}{M}\langle v,e\rangle,\qquad
\|v\|^2\le2U^3(P_2+\nu p_0^2). \tag{6}
$$

To prove it, fix $h=h_i$ and $a=a_i$. On the long-window starts let
$l_t=|[t,t+h-1]\cap[M]|/h$ and $P_h=\sum_t(1-l_t)u_h(t)$.
For an integer $j\ge1$ define $W_h(j)=n(n+1)/(2h)$ with
$n=(h-j)_+$, and extend $W_h$ to $j\le0$ by $W_h(1)$.
A point $y\in S$ contributes $W_h(y)+W_h(M+1-y)$ to $P_h$.
For the left boundary this is the sum of $1-u/h$ for
$y\le u<h$, and reflection gives the right boundary. Set

$$
v_{h,t}=W_h(t)+W_h(M+2-L-t).
$$

For a short window containing $y$, its start satisfies $t\le y$
and $M+2-L-t\le M+1-y$. Since $W_h$ is decreasing, averaging over
the $L$ such windows gives
$P_h\le\sum_t v_{h,t}u_L(t)/L$. The sum of $W_h(j)$ on positive
integers is $(h^2-1)/6$ by summing $n(n+1)/(2h)$. The $L-1$
further starts each contribute at most $h/2$ on the left, and
likewise on the right. Thus

$$
P_h\le (k/M)(h^2/3+Lh)+\langle v_h,e\rangle . \tag{7}
$$

Use the long-window comparison profile $b_t=1-a(1-l_t)$.
There are two ramps where $l_t=j/h$, $1\le j<h$, and $M-h+1$
central starts where $l_t=1$. Summing $1-l_t$ and $(1-l_t)^2$
gives $h-1$ and $2h/3-1+1/(3h)$ respectively. Hence

$$
\sum_t b_tu_h(t)=hk-aP_h,\qquad
\sum_t b_t^2=M+h(1-2a+2a^2/3)-(1-a)^2+a^2/(3h).
$$

Expand $\sum_t(u_h(t)-(hk/M)b_t)^2\ge0$ and use (4). This gives

$$
q_h\le\frac{k}{2}+\frac{h}{2}(1-k^2/M)-\frac12+
 \frac{k^2}{M^2}\left[
 \frac{h^2}{2}(1-2a+2a^2/3)-\frac h2(1-a)^2+\frac{a^2}{6}\right]
 +\frac{ak}{M}P_h.
$$

After (7) the $h^2$ coefficient in the square brackets is
$1/6+(1-a)^2/3$. Use $1-k^2/M\le2\tau$, $k^2\le M$,
$0\le a\le1$, and $-1/2+k^2a^2/(6M^2)\le0$. The result is

$$
q_h\le k/2+\tau h+\frac{h^2}{M}\left(\frac16+\frac{(1-a)^2}{3}\right)
 +Lh/M+\frac{ak}{M}\langle v_h,e\rangle .
$$

Now $Q=\sum_i c_i q_{h_i}$. Sum the last bounds, put
$v=\sum_i c_i a_i v_{h_i}$, and use $kM/U^2\le\nu$,
$\tau M/U\le1+\nu$ and $L/U\le\nu$. This proves the first part of
(6).

The left and right contributions to $v$ have disjoint positive
supports because $2h_{\max}+L<M$. For positive integer $j$,
$\sum_i c_i a_iW_{h_i}(j)\le U p((j-1)/U)$ by $n(n+1)\le(n+1)^2$
on the support of each term. At the $L-1$ nonpositive starts the
left contribution is at most $U p_0$. For decreasing $p^2$,
$\sum_{j\ge1}p((j-1)/U)^2\le p_0^2+U P_2$ by rectangles.
Reflection and $L/U\le\nu$ give the norm bound in (6).

## 3. How many points have few representations?

Let $R_S(x)$ count ordered triples $(a,b,c)\in S^3$ with $a+b-c=x$.
Call $x$ exceptional when $x\in[M]\setminus S$ and $R_S(x)<r\tau m$.

**Lemma.** If (1) and (3) hold, the exceptional set $E$ satisfies

$$
|E|<\frac{sU}{(1-\nu)m}\le\frac{s}{1-\nu}\,\tau m. \tag{8}
$$

Partition the first $2h_{\max}J$ points into $J=\lfloor
M/(2h_{\max})\rfloor$ successive blocks of length $2h_{\max}$.
By (1), $J\ge1/\nu$. Choose a block containing at most $|E|/J$
exceptional points, and let $X$ consist of the exceptional points
outside this block. Give $x\in X$ direction $\sigma_x=+1$ if it is
left of the block and $-1$ if it is right of the block. The next
$h_{\max}-1$ points from $x$ in that direction are in $[M]$. For a
left point and a right point these two intervals are disjoint and
ordered from left to right.

For any $B\subseteq X$ of size $b$, let $f(d)$ be the number of
$x\in B$ with $x+\sigma_xd\in S$, for $1\le d<h_{\max}$. Then

$$
\sum_{d=1}^{h_{\max}-1} f(d)(f(d)-1)\le b(b-1). \tag{9}
$$

Indeed, fix distinct ordered $x,y\in B$. If their directions agree,
the corresponding two points of $S$ have difference $x-y\ne0$,
so the ordered pair, and hence $d$, is determined. If their directions
are opposite, the two points have sum $x+y$. The unordered pair is
determined, and the point from the left side is strictly smaller by
the block separation. This again determines $d$. This use of sum
uniqueness allows a single bound for exceptions at both ends of
$[M]$.

For $x\in X$ put

$$
F_x=\sum_{1\le d<h_{\max}}g(d/U)\,{\bf1}_{x+\sigma_xd\in S}.
$$

If $d\in D$ contributes and $a=x+\sigma_xd$, write
$\sigma_xd=u-v$ with $u,v\in S$. Then $(a,v,u)$ is counted by
$R_S(x)$, and for fixed $x$ distinct $d$ give distinct $a$. Thus
the sum of the contributions with $d\in D$ is at most
$g_0 R_S(x)\le g_0 r\tau m$. For the missing differences apply
(2) and then (9). For every $B\subseteq X$ this proves

$$
\sum_{x\in B}(F_x-g_0 r\tau m)\le b(b-1)+Q. \tag{10}
$$

To bound $F_x$ from below, first take $\sigma_x=+1$. Give the
short-window start $t=x+j-L+1$ weight $z_t=g(j/U)$ for
$L\le j<h_{\max}$, with zero weight elsewhere. Every point of that
window has distance $d$ from $x$ with $1\le d\le j$, hence weight
$g(d/U)\ge g(j/U)$. Each point belongs to at most $L$ such windows.
For $\sigma_x=-1$ use the reflected construction, taking start
$t=x-j$ for the window $[x-j,x-j+L-1]$. In both cases

$$
F_x\ge \rho\sum_t z_t+\langle z,e\rangle,\qquad
\sum_t z_t\ge U G-Lg_0,\qquad \|z\|^2\le U G_2 . \tag{11}
$$

For the last two inequalities, the right-endpoint sum for decreasing
$g$ on the grid of mesh $1/U$ loses at most $g_0$ against $U G$,
and dropping the first $L-1$ terms loses at most $(L-1)g_0$.
The right-endpoint sum for $g^2$ is at most $U G_2$.

Set $b_0=sU/m$. Apply (6) and (11) together. The deviation is the
inner product of $e$ with $z-kv/(Mb_0)$. Both $z$ and $v$ have
nonnegative coordinates, so

$$
\left\|z-\frac{k}{Mb_0}v\right\|^2
 \le U\left(G_2+\frac{2(P_2+\nu p_0^2)}{s^2}\right),
$$

using $k/(Mb_0)\le 1/(sU)$. By (5),
$(M/U)\|e\|^2\le(2+2\nu)(1+\nu)$. The lower bound in (11) for the
weight sum is positive by (3). Consequently Cauchy–Schwarz and
$\tau M/U\le1+\nu$ give, for every $x\in X$,

$$
F_x-g_0r\tau m-Q/b_0
 \ge\frac U m\left[(1-2\nu)(G-\nu g_0)
        -(1+\nu)r g_0-Q_0/s-\sqrt{V_0}\right]>b_0. \tag{12}
$$

If $|X|\ge b_0$, sample $B\subseteq X$ by independently keeping each
point with probability $b_0/|X|$. Then $\mathbb E b=b_0$ and
$\mathbb E[b(b-1)]\le b_0^2$ by counting ordered pairs. In (10),
the expectation of the left side is strictly larger than $b_0^2+Q$
by (12), a contradiction. Since $|X|\ge(1-\nu)|E|$, this proves
(8), including the possible nonintegrality of $b_0$.

## 4. The one-step containers

For $T\subseteq[M]$ put $C(T)=\{x\in[M]:T\cup\{x\}\text{ is Sidon}\}$.
Use the first row of (3), so $s=65.604$, $r=1/70000$, and put

$$
K=s/(1-\nu)-1+\nu<64.605 .
$$

**Container lemma.** Under (1) there is a family of such $C(T)$
covering every Sidon $k$-set in $[M]$, each of size at most
$(1+K\tau)m$. Its cardinality is at most

$$
\exp\!\left(F\tau^{-1/3}M^{1/3}(\log M)^{4/3}\right),\qquad
F=(1+\nu)(2/3+1/128)(9/r)^{1/3}, \tag{13}
$$

where $\log$ is the natural logarithm.

Here is the fingerprint argument from PG Lemma 4.4 with its constants.
For $x\notin S\cup E$, each triple $a+b-c=x$ supplies the support
$\{a,b,c\}\subseteq S$, whose inclusion in $T$ excludes $x$ from
$C(T)$. Since $x\notin S$, $c$ differs from $a,b$. A support of
size three determines $c$ from $2c=a+b+c-x$ and allows at most two
orders for $a,b$. On a two-point support the possibilities $2a-c=x$
and $2c-a=x$ cannot both hold for distinct $a,c$. Thus there are
at least $R_S(x)/2$ distinct supports. A vertex in the negative role
determines the positive unordered pair by its sum. In a positive role
it determines the two remaining entries by their nonzero difference.
The degree of the family of supports is therefore at most two. Any
support meets at most three others, so a maximal disjoint family has
at least $R_S(x)/8\ge r\tau m/8$ members. This argument includes
violations with $a=b$.

Select each seed point independently with probability
$q=\min(1,(9\log M/(r\tau m))^{1/3})$. If $q<1$, for each such $x$
the chance that none of the disjoint supports is selected is at most
$\exp(-q^3 r\tau m/8)=M^{-9/8}$, since each support has at most three
points. The union bound over $[M]$ costs at most $M^{-1/8}$. Put
$B=(1+\nu)qm$. By Markov's inequality the probability of selecting more
than $B$ points is at most $1/(1+\nu)$. By (1) and $\tau\le\nu$,
$M\ge 256\nu^{-8}=2^{264}$, so $M^{-1/8}\le\nu/2<\nu/(1+\nu)$.
Hence some $T\subseteq S$ of size at most $B$ excludes all these $x$.
If $q=1$ take $T=S$ directly. We have
$S\subseteq C(T)\subseteq S\cup E$, and (8) gives

$$
|C(T)|\le k+|E|<
(1-\tau)m+1+\frac{s}{1-\nu}\tau m
\le(1+K\tau)m.
$$

Take all fingerprints of size at most $B$ and retain the containers
satisfying this size bound. We have $M^{1/3}\le B\le M$. For the
lower bound use $m\ge M^{1/3}$ if $q=1$ and
$qm=M^{1/3}(9\log M/(r\tau))^{1/3}$ otherwise. With $z=B/M\le1$,
the binomial theorem bounds the count by
$z^{-B}(1+z)^M\le(eM/B)^B$, since $z^{j-B}\ge1$ for $j\le B$.
Also $\log M\ge264\log 2>128$, using $\log 2=\int_1^2 dt/t>1/2$.
Thus $1+\log(M/B)\le(2/3+1/128)\log M$. Multiplying by
$B\le(1+\nu)(9/(r\tau))^{1/3}M^{1/3}(\log M)^{1/3}$ proves (13).
A larger Sidon set is also contained in one
container, by choosing a $k$-element seed in it and using the same
$T$. The second row of (3) separately applies to the original
stability proof's cutoff $\lfloor500\tau M\rfloor/(10000m)$, since
this is at most $\tau m/20$. In particular the original construction
can already filter its containers using (8) with $s=67.01$.

## 5. Random deletion in one container

Use the rational parameters

$$
R=\frac{1045}{16},\qquad \beta=2^{-20},\qquad
\theta=\frac{R(1-\beta-\nu)}{R+K},\qquad
\delta=\frac{3951911}{2^{160}},\qquad \tau=\theta\delta,\qquad
\gamma=\beta^2/4 .
$$

In particular $1/2<\theta<1-\beta$ and
$d_0=1-\beta-\nu-\theta=K\theta/R>1/4$.
Delete each point of $[M]$ independently with probability $\delta$.

**Transcript estimate.** Suppose a finite hypergraph has rank at
most four and every transversal has size at least the integer $t\ge1$.
For an integer $0\le j<t$ let the event be that after deletion the
induced hypergraph has a transversal of size at most $j$. PG Lemma
3.1, its first displayed bound, gives probability at most

$$
4^t\sum_{l=t-j}^t {t\choose l}\delta^l .
$$

If $t-j\ge\varepsilon t$, $0<\varepsilon<1$, and
$\delta\le\varepsilon/(1-\varepsilon)$, this is at most
$[4\exp(H(\varepsilon))\delta^\varepsilon]^t$, with
$H(u)=-u\log u-(1-u)\log(1-u)$. Indeed multiply each term of
the sum by $\mu^{l-\varepsilon t}\ge1$ with
$\mu=\varepsilon/((1-\varepsilon)\delta)$, then sum all $0\le l\le t$.
The factor $\mu^{-\varepsilon t}(1+\mu\delta)^t$ gives the stated
entropy exponent. This is the exact Chernoff estimate of the
re-optimization.

For $\varepsilon=1/R$ write $p=1045$, $q=16$. The $p$-th power of
the base is exactly

$$
4^p R^q (R/(R-1))^{p-q}\delta^q\ \le\ 1-p\beta^2 . \tag{14}
$$

This rational inequality also explains the numerator of $\delta$.
It is the largest one at denominator $2^{160}$ satisfying (14).
The checker obtains it with four integer square roots. Since
$\delta<\min(\beta^2,1/(R-1))$, the transcript base is at most
$e^{-\beta^2}\le e^{-\delta}$. Keeping the first of these bounds
will reduce the host threshold. [Exact comparison](constants.py)

**Single-container lemma.** Suppose (1) holds and
$2M^{1/4}\le\nu\delta m$. In any container $C$ of size
$n\le(1+K\tau)m$, the probability that a Sidon $k$-set survives
is at most $2e^{-\gamma\delta m}$.

If $n<k$ the probability is zero. Otherwise $n\ge k\ge m/2$.
Write $Z$ for the deleted points of the container. The binomial
lower-tail bound gives

$$
\Pr\bigl(|Z|<(1-\beta)\delta n\bigr)
 \le e^{-\beta^2\delta n/2}\le e^{-\gamma\delta m}. \tag{15}
$$

For completeness, apply Markov's inequality to $e^{-u|Z|}$ with
$u=-\log(1-\beta)>0$. Its mean is
$(1-\delta+\delta e^{-u})^n\le \exp(-\beta\delta n)$.
The resulting exponent is $-\delta n[\beta+(1-\beta)\log(1-\beta)]$.
The bracket is at least $\beta^2/2$ by integration of
$-\log(1-\beta)\ge\beta$.

On the complementary event, a surviving Sidon $k$-set would have a
complement among the survivors of size at most

$$
j=\left\lfloor n-(1-\beta)\delta n-(1-\theta\delta)m\right\rfloor .
$$

If $j<0$ this is impossible. Otherwise
$n\ge(1-\theta\delta)m/(1-(1-\beta)\delta)>m$.
The hypergraph on $C$ has as edges the supports of nontrivial
equalities of two pair sums. Independent sets are exactly Sidon
sets, and the rank is at most four. PG Lemma 3.2(iii) applies since
$M\ge16$. Every independent set has size less than $m+2M^{1/4}$,
so $t=n-\lfloor m+2M^{1/4}\rfloor$ bounds every transversal from
below. Using the floors in these directions gives

$$
t-j\ge(1-\beta)\delta n-(\theta+\nu)\delta m
    \ge d_0\delta m,\qquad t\le n-m\le K\theta\delta m .
$$

The upper bound uses $\lfloor m+2M^{1/4}\rfloor\ge m$.
Thus $t$ is a positive integer, $0\le j<t$, and $t-j\ge t/R$.
The complement of a surviving Sidon $k$-set hits every surviving
edge. The transcript estimate bounds the probability of this event
with $|Z|\ge(1-\beta)\delta n$ by
$e^{-\beta^2t}\le e^{-\gamma\delta m}$. Adding (15) proves the lemma.

## 6. Explicit threshold and trimming to exactly N points

The following finite checks imply every size hypothesis above.
Put $D_0=2^{1480}$. In the first line $\tau\le\nu/(4H)$ is a
separate check on the parameters.

$$
\begin{aligned}
D_0&\ge \max\left\{
 \left(\frac{16}{\nu^2\tau^2}\right)^2,\quad
 \frac{200}{\nu\tau},\
 \left(\frac{2}{\nu\delta}\right)^4,\
 \frac{32}{\delta^3},\
 \left(\frac{4}{\gamma\delta}\right)^2\right\},\\
D_0&\ge
 \left(\frac{2F}{\gamma\delta}\right)^6
 \tau^{-2} (1480\cdot 7/10)^8 . \tag{16}
\end{aligned}
$$

Both are integer or rational comparisons. The checker searches over
integer exponents and obtains 1480 as the first satisfying this
test. Since $\log 2<7/10$ (the cubic Taylor lower bound for
$e^{7/10}$ exceeds 2), the second line also holds with
$(\log D_0)^8$. The function $x/(\log x)^8$ increases for $\log x>8$,
which includes $x\ge D_0$. Hence for every $M\ge D_0$, (13) and
(16) imply

$$
|\mathcal C|\le\exp\!\left(F\tau^{-1/3}M^{1/3}(\log M)^{4/3}\right)
 \le \exp(\gamma\delta\sqrt M/2).
$$

Take any integer $N\ge D_0$ and $M=\lfloor N/(1-\delta-\delta^2)\rfloor$.
Then $N\le M\le2N$ since $1/2<1-\delta-\delta^2<1$. Let $Y$ be
the surviving subset of $[M]$. A surviving Sidon $k$-set lies in
one of the deterministic containers, so its existence has probability
at most $2\exp(-\gamma\delta\sqrt M/2)\le 2e^{-2}<1/2$.
Also $N<(1-\delta-\delta^2)(M+1)$, so
$\mathbb E|Y|-N>\delta^2M-1\ge\delta^2M/2$. The variance is
$M\delta(1-\delta)\le M\delta$. Chebyshev's inequality and (16)
give $\Pr(|Y|<N)\le4/(\delta^3 M)\le1/8$. Some $Y$ therefore has
at least $N$ points and no Sidon $k$-set.

Choose any $N$ points of this $Y$. Its Sidon subsets have integer
size at most $k-1<(1-\tau)\sqrt M$. Since
$(1-\delta-\delta^2)M\le N$, it suffices that

$$
(1-\delta_*)^2(1-\delta-\delta^2)\ge(1-\tau)^2 .
$$

The largest saving on the grid $2^{-164}\mathbb Z$ satisfying this
comparison with $0\le\delta_*\le1$ is $172383/2^{164}$. This follows
by squaring positive rationals, testing this numerator and the next,
or by the single integer square root in the checker. This proves
the strict bound in the theorem. [Threshold and rounding calculations](constants.py)

## 7. Direct substitution of the earlier stability coefficient

For a check of the transfer using the previous container theorem
itself, keep $K=3600$ and its cutoff $h_0/(10000m)$ with
$h_0=\lfloor500\tau M\rfloor$. Under (1), $h_0\ge499\tau M$.
The stability proof and its verification give at most
$\exp(4(3240000/(499\tau))^{1/3}M^{1/3}(\log M)^{4/3})$ containers.
In particular (13) holds with $F=75$, since $4^3(3240000/499)<75^3$.
To derive the
needed cover within this note, the second row of (3) gives (8) for
this cutoff. The fingerprint proof in §4 applies to the cutoff, which
is at least $(499/10000)\tau m$, so its count also satisfies (13)
with $F=75$ and its size
bound is stronger than $(1+3600\tau)m$. Its fingerprints also obey
the earlier size cap obtained from $R_S(x)/162$ disjoint supports.
[Stability proof and fingerprint count](../upper-stability/NOTES.md)

In §5 substitute $R=14403/4$, $\delta=303/2^{7223}$, and
$\theta=R(1-\beta-\nu)/(R+3600)$, keeping $\beta,\nu,\gamma$.
Again $d_0=3600\theta/R>1/4$. With $p=14403$, $q=4$, exact
comparison gives $4^p R^q(R/(R-1))^{p-q}\delta^q\le1-p\beta^2$.
Thus (15) and the single-container bound apply. Substituting these
rationals and $F=75$ in (16) gives $N\ge2^{58138}$. The final
comparison is $(1-2^{-7229})^2(1-\delta-\delta^2)\ge(1-\theta\delta)^2$.
This proves the stated saving using the accepted coefficient alone.
[Direct substitution in exact arithmetic](constants.py)

## Sources and verification

The independent stability audit (task t-ef723f3251) checked the boundary
and mixed-moment identities underlying the earlier coefficient 3600.
The independent weak-Sidon audit (task t-b7049aa75b) treats equal
sums of pairs with distinct summands, which permits
three-term progressions. The theorem here uses the repeated-summand
convention throughout, including in (9) and the fingerprint argument.
The new bounds and the five-window calculation are paper results.
The repository Lean check audits the existing Lean development.
[Stability verification](../upper-stability/VERIFY.md) · [Weak-Sidon proof audited in t-b7049aa75b](../upper-weak/NOTES.md)

For context on the other side of #530, Bailleul and Riblet obtained
the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$.
The literature comparison for this note was limited to the supplied
offline sources. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [Dohyun Park](https://doi.org/10.5281/zenodo.24528338)
