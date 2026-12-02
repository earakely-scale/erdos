# Verification of the weak-Sidon constant gap

**The paper proof checks.** For every sufficiently large $N$ it gives an
$N$-element set of positive integers whose largest weak Sidon subset has
size strictly below $(1-\varepsilon)\sqrt N$, with
$\varepsilon=2^{-(2^{16416}+3)}$. Every weak Sidon cover of the same set
has more than $\sqrt N/(1-\varepsilon)$ members. The threshold in $N$ is
existential. The verification below is on paper, with an exact arithmetic
check of the constants.

Line numbers refer to the proof introduced in commit `22181ce`.
The comparison is with Shubham Milind Phal and Gemini, *An Upper Bound
Below $\sqrt N$ for Guaranteed Sidon Subsets of $N$-Element Sets*. Lemma
numbers refer to the offline copy of `paper/erdos_530.tex`, SHA-256
`ff6e73d70a14425b87947cd707c0c821590f04dcd820f6e643d4c9a2e3e3a930`.
[Accepted proof](NOTES.md) · [Phal–Gemini paper](https://github.com/shubhamphal/erdos-530/blob/HEAD/paper/erdos_530.tex)

## The convention and the questions (lines 3–33, checked)

Alon and Erdős count unordered representations with distinct summands on
p. 201. They ask there whether the guaranteed size $H_N$ is asymptotic
to $\sqrt N$. Their proof on p. 202 uses four-element edges for
collisions, and the covering question on p. 203 uses the same $B_2$
convention. In the integers, cancelling a shared summand shows that two
different pairs of distinct elements with equal sums use four different
elements. Thus a three-term progression is permitted. [Alon and Erdős, 1985, pp. 201–203](https://www.renyi.hu/~p_erdos/1985-07.pdf)

Phal–Gemini's equation (1.1) also tests doubled summands, so their
Theorem 1.1 and Corollary 1.3 use the strong convention, with saving
$2^{-1050004}$ for $N\ge2^{29400300}$.

## Repeated differences (lines 37–46, checked)

For $d>0$ consider the edges $\{a,a+d\}$ in $S$. Disjoint edges with
starts $a,b$ would give the forbidden equality $a+(b+d)=b+(a+d)$.
In each residue class modulo $d$ the edges form a subgraph of a path.
A pairwise intersecting family therefore has at most two edges.
Two such edges form one progression of step $d$. Its midpoint determines
its endpoint pair uniquely, since two different endpoint pairs would
have the same sum. Assigning each repeated positive $d$ to its midpoint
is consequently injective. This replaces unique nonzero differences in
Phal–Gemini §2.1 by $r(d)\le2$ for $d\ne0$ and at most $2k$ signed
differences of multiplicity two, counting both signs. For example,
$\{1,2,3\}$ attains $r(1)=2$.

## Window identities and the global size bound (lines 48–61, checked)

Use all $L_h=M+h-1$ integer starts from $2-h$ to $M$. Each point
contributes to $h$ windows and each ordered pair of difference $d$ to
$a_h(d)=(h-|d|)_+$ windows, including pairs near either endpoint.
Let $U_h$ be the total $a_h$-weight of missing nonzero signed differences
and $E_h$ the total weight of signed differences occurring twice. Expanding
the square and using $\sum_{d\ne0}a_h(d)=h(h-1)$ gives

$$
\sum_t F_h(t)=hk,\qquad
\sum_t F_h(t)^2=hk+h(h-1)-U_h+E_h\le h^2+3hk.
$$

The extra term in Phal–Gemini Lemma 3.2(ii)'s identity is $E_h\le2hk$.
Also $\binom{k}{2}=\sum_{d>0}r(d)\le2(M-1)$, so $k\le3\sqrt M$ for
$M\ge1$. With $h=\lceil M^{3/4}\rceil$, Cauchy–Schwarz gives

$$
k^2\le L_h(1+3k/h)
\le (M+M^{3/4})(1+9M^{-1/4})
\le (\sqrt M+5M^{1/4})^2.
$$

This supplies an absolute error constant in the weak version of Lemma
3.2(iii), including for the largest weak Sidon subset of an arbitrary
container inside $[M]$.

## Subinterval estimates (lines 65–88, checked)

Here $J=16384$, $\lambda_j=2^{12+j}$ for $0\le j<J$,
$\Lambda=2^{16395}$, $K=32768\Lambda=2^{16410}$, and
$0<\delta<1/(16\Lambda)$. Fix $\delta$ before letting $M$ increase.
Put $k=\lceil(1-3\delta/4)\sqrt M\rceil$, $h=\lfloor\delta M\rfloor$
and $w=w_j=\lfloor\lambda_j\delta M\rfloor$. Uniformly in $j$, for large
$M$ we have $h\ge1$, $h/w\le\delta M/w\le1/2048$ by $\lambda_0=4096$,
and $w<M/16$. Rounding preserves disjoint bands because
$w_{j+1}=\lfloor2\lambda_j\delta M\rfloor\ge2w_j$.

The variance about $hk/L_h$ is at most $h^2(1-k^2/L_h)+3hk$.
The first coefficient is at most
$1-(1-3\delta/2)/(1+\delta)\le5\delta/2$. Also $k\le\sqrt M$
eventually and $h\ge\delta M/2$ eventually, so $3k/h\le\delta$ for
large $M$. This gives the stated $4\delta h^2$ variance bound.

For an interval $I$ of length $w$ in $[M]$, the $v_-=w-h+1$ windows
wholly in $I$ contribute at most $h|S\cap I|$. The $v_+=w+h-1$
windows meeting $I$ contribute at least that much. All these starts
are among the $L_h$ admissible ones. For either sum, Cauchy–Schwarz
bounds its error about $v_\pm hk/L_h$ by $2h\sqrt{\delta v_\pm}$.
Write $q=1/2048$. After division by $h$ and normalization by $w/\sqrt M$,
the error is at most $2\sqrt{q(1+q)}<1/16$. The mean factor
$k\sqrt M/L_h$ is at least $(1-3/64)/(1+1/16)=61/68>4/5$ and is
eventually at most $1\le11/10$. Hence the normalized density lies between

$$
(4/5)(1-q)-1/16=1887/2560>1/2
\quad\text{and}\quad
(11/10)(1+q)+1/16=23819/20480<2.
$$

This is the inner- and outer-window argument of Lemma 4.1 with the
repeated-difference contribution included in the variance.

## Missing differences (lines 90–102, checked)

Take $H=4w$. The exact second moment above and its Cauchy–Schwarz lower
bound $(Hk)^2/L_H$ yield

$$
U_H\le H^2(1-k^2/L_H)+3Hk
    \le H^2(2\delta+H/M)+3Hk.
$$

Indeed $k^2\ge(1-3\delta/2)M$ and $L_H\le M+H$.
Each missing positive $d\in[w,2w-1]$ contributes $H-d\ge2w$.
Dividing by $2w$ gives $16w\delta+32w^2/M+6k\le48w^2/M+6k$.
Uniformly in the bands, $w\ge\delta M$ eventually, so $6k=o(w^2/M)$.
This proves the advertised $128w^2/M$. Reversing ordered pairs gives
the same bound for negative $d$. Lemma 4.2 in the strong proof controls
a one-sided weighted sum at a single scale using a boundary weight.
Here the coarser estimate is made separately at each of the disjoint
scales. The later sum over those scales supplies the required margin.

## Extensions and the band count (lines 104–146, checked)

**Progressions at an outside point.** For $x\ne y$, the map
$s\mapsto(2s-x,2s-y)$ injects $P_x\cap P_y$ into the representations
of $y-x$, giving $|P_x\cap P_y|\le2$. For $b$ exceptional points with
$|P_x|\ge T=w_0/(8\sqrt M)$, let $m_s$ count how many of their $P_x$
contain $s$. Then

$$
(bT)^2\le k\sum_s m_s^2\le k\bigl(bk+2b(b-1)\bigr).
$$

For $b>0$ this gives $b(T^2-2k)\le k^2$. Since $T/\sqrt M\to512\delta>0$,
the denominator is eventually positive and the number of exceptions
is $O_\delta(1)$ uniformly in $S$. This removes the new possibility
of many representations arising solely from allowed progressions.

**Represented and missing distances.** Take a remaining outside $x$ in
the left half, allowing $x\le\lceil M/2\rceil$. The interval
$[x+w,x+2w-1]$ lies in $[M]$. If $s$ is in this interval and
$x-s=u-v$ with $u,v\in S$, then $x+v=s+u$. Here $u\ne v$ and $s=v$
would force $u=x\notin S$. The case $u=s$ gives $v=2s-x$, counted
in $P_x$. Every other representation uses four distinct elements.
For a point with fewer than $T/3$ conflict triples, at most $T$
choices of $s$ come from those triples and fewer than $T$ from $P_x$.
The lower window bound leaves at least
$w/(2\sqrt M)-2T\ge w/(4\sqrt M)$ choices of $s$ with $r(x-s)=0$.
This counts choices of $s$, so multiple representations of one
distance cause no overcount in the subtraction.

**Off-diagonal collisions.** Let $B$ be the set of these low-conflict
points on the left and $b=|B|>0$. For a missing $d=x-s$ in band $j$
write $n_d$ for its cross-pair count and $X_j=\sum n_d$. The window
bounds give $wb/(4\sqrt M)\le X_j\le2wb/\sqrt M$. In particular the
index set of missing distances is nonempty. Cauchy–Schwarz gives

$$
D_j=\sum_d n_d(n_d-1)
 \ge \frac{X_j^2}{128w^2/M}-X_j
 \ge \frac{b^2}{2048}-\frac{2wb}{\sqrt M}.
$$

An ordered collision $(x,s),(y,t)$ has $x\ne y$ and $s-t=x-y$.
For a fixed ordered $(x,y)$ there are at most **two** choices of
$(s,t)$ in all bands together. Each choice fixes $d=x-s$, and hence
its band. Thus $\sum_j D_j\le2b(b-1)$. If
$b\ge8192\Lambda\delta\sqrt M$, the loss $2wb/\sqrt M$ is at most
$b^2/4096$. The sum over $J$ bands would be at least
$(16384/4096)b^2=4b^2$, a contradiction.

Reflect both $S$ and $x$ by $\phi(z)=M+1-z$ to bound the right half.
Pair-sum equalities are preserved and
$2\phi(s)-\phi(x)=\phi(2s-x)$, so both exception conditions are
preserved as well. The two halves contribute less than
$16384\Lambda\delta\sqrt M$ outside the $O_\delta(1)$ exceptions.
The latter fit in the remaining $16384\Lambda\delta\sqrt M$ for all
sufficiently large $M$. This proves the $K\delta\sqrt M$ extension
bound. In Lemma 4.3 the analogous off-diagonal count is $b(b-1)$ by
uniqueness of nonzero differences. Holding its other estimates fixed,
the factor of two changes that lemma's single-scale margin from
$(23/50)^2-1/5=29/2500$ to $(23/50)^2-2/5=-471/2500$.

## Fingerprints and container count (lines 150–172, checked)

Fix $x\notin S$ and $y\in S$. In a conflict where $x,y$ are on the
same side, weak Sidonicity determines the other unordered pair of
distinct elements from $x+y$. On opposite sides, the two remaining
elements give an ordered difference $x-y\ne0$, with at most two
possibilities. Thus $y$ has degree at most three in the family of
conflict triples. This degree occurs already for $S=\{1,2,3,5\}$ and
$x=4$. The vertex $2$ occurs in the three conflicts $1+4=2+3$,
$2+4=1+5$ and $3+4=2+5$. Choosing a triple removes at most $3\cdot3=9$
triples intersecting it. From $T/3$ triples this gives at least
$T/27$ pairwise disjoint ones. In Lemma 4.4 the corresponding degree
is two and a fingerprint edge can have size two. Here each edge is a
triple and only four-point equalities exclude $x$. Both $2x=a+b$ and
$x+v=2s$ are allowed.

For $p=M^{-1/12}$, disjoint triples are detected independently by a
Bernoulli $p$-sample $R\subseteq S$. The probability of missing one
specified high-conflict point is at most $(1-p^3)^{T/27}$.
Multiplying by $M$ still gives $o(1)$ since
$p^3T/27\sim(512\delta/27)M^{1/4}$. Markov bounds
$\Pr(|R|>2pk)\le1/2$, so both requirements hold for some $R$.
Every $s\in S$ passes the four-distinct-elements test defining $C(R)$.
Every outside point retained by this choice belongs to the exception
set, so $k\le|C(R)|\le k+K\delta\sqrt M$.

With $t=\lfloor2pk\rfloor=O(M^{5/12})$, the deterministic list of all
size-qualified containers has at most $(t+1)M^t$ members. Its logarithm
is $O(M^{5/12}\log M)=o(\sqrt M)$. It covers every weak Sidon $k$-set
before the random host is sampled.

## Hitting-set deletion (lines 176–192, checked)

At depth $i<\tau$, the $i$ distinct labels on the path cannot hit all
edges. Branching on the first uncovered edge therefore gives at most
four choices of a fresh vertex, using an edge order fixed before any
deletions. If $T'$ is a minimum cover of the edges surviving deletion,
$D\cup T'$ hits every original edge. There is a path of length $\tau$
using just these vertices, at least $\tau-|T'|=\tau-\tau_D$ of them
in $D$. When $\tau<a$ the drop event is empty, including $\tau=0$.
Otherwise on the event of a drop of at least $a$, some fixed path
contains a deleted subset of size $\lceil a\rceil$. There are at most
$4^\tau$ paths, at most $2^\tau$ subsets per path, and probability
$\delta^{\lceil a\rceil}\le\delta^a$ per such subset. This proves
$8^\tau\delta^a$. It also follows from the first, binomial-sum bound
of Lemma 3.1 with rank four and $s=\tau-\lceil a\rceil$.

## Host and single-container probabilities (lines 194–224, checked)

Set $\delta=2^{-64K}$. Since $64K=2^{16416}>16410$, we have
$\delta<1/(16\Lambda)$ and $K\delta<1$. With
$M=\lceil N/(1-\delta-\delta^2)\rceil$, the expected retained size
$(1-\delta)M$ is at least $N+\delta^2 M$. Hoeffding for the $M$
independent trials bounds the insufficient-size probability by
$\exp(-2\delta^4M)$. Theorem 1.1 uses a floor for $M$ and a
Chebyshev estimate for this event.

For each fixed retained container, let $\alpha$ be its maximum weak
Sidon subset size. The $\alpha<k$ case on line 201 has zero survival
probability. In the other case $\alpha\ge k$. Put a hyperedge on each
four-element collision. Weak Sidon subsets are exactly the independent
sets, so $\tau=|C|-\alpha\le K\delta\sqrt M$, and after deletion the
maximum is exactly $\alpha-|D|+\tau-\tau_D$. Proposition 3.3 uses
edges of sizes three and four for the strong convention. Using only
four-element collisions here makes this identity apply to the weak
maximum, including when $C$ contains a three-term progression.

For $a=\delta\sqrt M/16$ and $\tau\ge a$, the base-two logarithm of
the drop bound is at most
$3K\delta\sqrt M-64K(\delta\sqrt M/16)=-K\delta\sqrt M$.
Also $\mathbb E|D|\ge\delta k$ exceeds $(7/8)\delta\sqrt M$ by
at least $(1-3/64-7/8)\delta\sqrt M=(5/64)\delta\sqrt M>a$.
Eventually $|C|\le2\sqrt M$, uniformly in $C$. Hoeffding bounds this
lower-tail probability by $\exp(-2a^2/|C|)\le\exp(-\delta^2\sqrt M/256)$.
Outside the two events the maximum is at most

$$
\sqrt M+5M^{1/4}-(7/8-1/16)\delta\sqrt M
<(1-3\delta/4)\sqrt M\le k
$$

as soon as $5M^{1/4}<\delta\sqrt M/16$. Put
$c=\min\{K\delta\log 2,\delta^2/256\}>0$. The probability of either
an undersized host or a surviving weak Sidon $k$-set is at most

$$
e^{-2\delta^4M}+2\exp\bigl(O(M^{5/12}\log M)-c\sqrt M\bigr)=o(1).
$$

This union bound uses the deterministic container list, so overlaps
among its members cause no dependence problem. Trimming a successful
host to $N$ elements preserves the absence of a weak Sidon $k$-set.

## Converting the gap and counting a cover (lines 226–238, checked)

For $0<\delta\le1/16$ the exact square difference is

$$
(1-\delta-\delta^2)-(1-9\delta/16)^2
=\delta(1/8-337\delta/256)\ge (175/4096)\delta>0.
$$

Both sides of the square-root comparison are positive. Multiplying
the resulting bound by $1-\delta/8$ gives a strict surplus because

$$
(1-\delta/8)(1-9\delta/16)-(1-3\delta/4)
=\delta/16+9\delta^2/128.
$$

The ceiling in $M$ gives $N/M\to1-\delta-\delta^2$. The strict
limiting surplus, multiplied by $\sqrt M$, eventually exceeds the
rounding error of at most one in $k$. Thus $k\le(1-\delta/8)\sqrt N$.
Every weak Sidon set of size at least $(1-\delta/8)\sqrt N$ would
contain a weak Sidon $k$-subset.
For a cover $S_1,\ldots,S_m$ of the constructed $A$, each intersection
$A\cap S_i$ is weak Sidon. Since $N>0$, there is at least one member and

$$
N\le\sum_{i=1}^m|A\cap S_i|<m(1-\delta/8)\sqrt N .
$$

This proves the strict covering inequality, including covers with
overlapping pieces or pieces extending outside $A$. It uses the
heredity and counting step of Proposition 5.2 and Corollary 1.3.
Listing $A$ in increasing order gives a sequence in the 1985 question.
The fixed ratio $1/(1-\delta/8)>1$ contradicts the proposed
$(1+o(1))\sqrt N$ cover size.

The arithmetic can be reproduced offline from the repository root with
`python3 experiments/erdos530/upper-weak/verify_constants.py`. The
calculation uses integers and fractions. It compares dyadic powers by
their exponents and stores $64K$ as a 16,417-bit integer. [Independent arithmetic check](verify_constants.py)
