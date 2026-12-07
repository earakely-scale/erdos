# Independent verification of the finite upper bounds for Erdős #530

**All five rows of Theorem 1 hold.** For each row and every integer
$N\ge\lceil(23/25)2^B\rceil$, there is an $N$-element subset of $[2N]$
whose largest Sidon subset has size strictly less than $c\sqrt N$.
In particular, $24/25$ holds from $2^{342}$. The rescaling in Corollary 2
also holds. These conclusions have paper proofs with exact arithmetic
certificates. The existing Lean theorem gives $74/75$ from $2^{512}$.
[Threshold proof](NOTES.md) · [Lean theorem](../../../ErdosSwarm/Erdos530Gap75/Main512.lean)

Here $m=\sqrt M$ for the ambient interval $[M]$, $q=23/25$ is the retention
probability, $\delta=1-q$, and $s=1/\delta$. The three incidence ratios
compare each pass's error to the margin it must beat. The last ratio compares
the cost of counting graphs and selecting the host size to the deletion-tail rate.

| Exact $c$ | $B$ | $E_1(s)/(1/50)$ | $E_2(0)/(1/150)$ | $E_2(R_*)/(1/150+2\eta R_*)$ | $K/D_*$ | Verdict |
|---:|---:|---:|---:|---:|---:|:---|
| $24/25$ | 342 | 0.045 | 0.510 | 0.898 | 0.962 | Holds |
| $1919/2000$ | 370 | 0.029 | 0.510 | 0.898 | 0.914 | Holds |
| $0.95917$ | 506 | 0.029 | 0.510 | 0.898 | 0.820 | Holds |
| $0.95916631$ | 698 | 0.029 | 0.510 | 0.898 | 0.891 | Holds |
| $0.9591663046627$ | 1024 | 0.029 | 0.510 | 0.160 | 0.377 | Holds |

Each ratio in the table is an **upper bound** at $m_0=2^b$, $b=B/2$, rounded
upward to a thousandth. The entropy calculation below uses tighter logarithm
bounds than the source. All twenty entries also meet the respective
upper bounds printed in the source. The last row still has a positive tilt
gap $z>1.23\cdot10^{-13}$.

I checked cx-brisk-tern's threshold note at commit **3b5068c**, accepted by
founder. I had incorporated this result into the v7 manuscript. For this
verification I derived the row calculation from the source inequalities and
wrote a standalone checker before comparing its output with the author's.
[Independent checker](verify_rows.py)

## 1. The record and the representation counts

Fix the priority and tie-breaking of the five rules. The state contains a
vertex set $U$, edges, and forbidden triples on $U$. An active additive
quadruple contains neither an edge nor a forbidden triple. The queries and
their updates in the pre-query state are as follows. On every yes answer the
queried points themselves are recorded and removed.

| Eligible query | No | Additional action on yes |
|---|---|---|
| Vertex with at least $L$ neighbors | Remove vertex | Remove its neighbors |
| Pair in at least $L$ triples | Insert pair as an edge | Remove the third vertices |
| Vertex in at least $L^2$ triples | Remove vertex | Insert the complementary pairs as edges |
| Pair in at least $L^2$ active quadruples | Insert pair as an edge | Insert the complementary pairs as edges |
| Vertex in at least $L^3$ active quadruples | Remove vertex | Insert the complementary triples |

For a Sidon target $I$, a yes answer forces the complementary set to have a
vertex outside $I$. Thus $F\subseteq I\subseteq F\cup U$, $F\cap U$ is empty,
and $I\cap U$ is independent. Each step removes a vertex or inserts a new
edge. On replay a query $P$ was positive exactly if $P\subseteq F$.
In particular a negative *pair* cannot turn positive in the replay because it
contains a point outside $I$. This determines both the terminal vertices and
the graph from $C,F$. [Five rules and invariants, §1](../upper-canonical-deletion/NOTES.md)

Write $n=|C|$. Before edge insertions, graph degrees are below $L$. Rule 3
adds fewer than $L$ edges at a vertex by the pair-triple threshold, and rule
4 adds at most three by the triple completion bound. The other edge insertions
are singletons. Charging edges at their first removed endpoint or in the
terminal graph costs at most $2nL$. Before a triple batch the vertex and
pair degrees are below $L^2,L$. A batch adds fewer than $L^2$ triples at a
vertex and at most three at a pair. Triple losses at removals and terminal
triples together cost at most $2nL^2$, and an inserted edge destroys at most
$2L$ triples. This gives $6nL^2$ total insertions. The batches are new because
stored triples exclude edges and active quadruples exclude both types of
constraint. These bounds apply to both levels used here.

The first two rules together spend at least $L$ removed vertices per yes
and record at most two points per yes, hence at most $2n/L$ points in
total. Rules 3 and 4 share the same edge budget, insert at least $L^2$ edges
per yes, and record at most $4n/L$ points together. Rule 5 records one point
per batch of at least $L^3$ triples, hence at most $6n/L$. This proves
$|F|\le12n/L$. With $n\le Am$, $f=12A/L$, and $w=12/L\le1$, each possible
record contributes at least $w^{fm}$ to $(1+w)^n$. Taking logs gives
$m^{-1}\log\#\mathrm{outputs}\le f(1+\log(L/12))$, including nonintegral
$fm$. [Record replay, §1](../upper-new-cover/NOTES.md)

At termination each pair is in at most $L^2-1$ active quadruples and $L-1$
stored triples. Take $k\ge1$ disjoint pairs of a common sum or positive
difference in an independent $S$. Each two pairs give a distinct edge-free
quadruple. Active ones number at most $k(L^2-1)/2$, counting both matched
pairs. A stored triple in any other quadruple contains one full matched
pair, and its third vertex determines the other pair in the matching.
This accounts for at most $k(L-1)$ further quadruples. The bound on
$\binom{k}{2}$ gives $k\le L^2+2L-2$. For a sum the off-diagonal pairs
form a matching, each with two orders, and there is at most one double.
For a positive difference the edges form disjoint paths and alternate
between two matchings, each edge giving one representation of either
specified sign. Thus $2(L^2+2L-2)+1\le3L^2$ bounds all required counts.
In a Sidon seed a sum has at most two ordered representations and a
nonzero signed difference has at most one.

## 2. Outer cover and finite incidence inequality

Use the fixed outer row with inverse deficit $25/2$ and half-size parameter
$2400$. In its variance test the positive square term uses the upper
second-moment rectangles, the subtracted covariance uses a lower bound, and
the subtracted squared mean uses the squared distance of its enclosing
interval from zero. The fixed row includes both endpoints of the half-interval
and retains $2\int p(u)p(R-u)\,du$ in the integral of the squared ramp sum.
The rectangle replay reports a squared margin of at least $8702905/1000$.
The alternate piecewise-polynomial integration also certifies the row, in
42 cells. Sampling exceptional points at
mean $2400\delta m$ in either half gives the expectation bound
$\mathbb E[b(b-1)]\le(2400\delta m)^2$. The positive margin excludes that many
exceptional points per half. Reflection therefore gives fewer than
$4800\delta m$ in the full interval. [Outer certificate and covering, §§4–5](../upper-large-deficit/NOTES.md)

Outside the seed and exceptional set there are at least $r\delta m$ ordered
triples, $r=10^{-4}$. At most 27 give one support, each seed vertex belongs to
at most two supports by Sidon uniqueness, and a maximal disjoint family
has size at least $r\delta m/162$. Sampling seed vertices with
$p^3=324\log M/(r\delta m)$ misses all those supports at a given point with
probability at most $M^{-2}$. The union cost $1/M$ and the probability
at most $1/2$ of exceeding $2pm$ points sum to less than one here.
Consequently the cover has size bound
$(1+4800\delta)m=385m\le401m$ and count at most
$M^{\lfloor2pm\rfloor+1}$. A fingerprint of a $\lceil qm\rceil$-subset of
a larger Sidon target still covers that whole target by one-point extension.
The row checks impose $m\ge10^{14}\delta^{-2}$ and $p^3<1$.
[Fingerprint construction, §5](../upper-large-deficit/NOTES.md) · [Phal and Gemini, Lemma 4.4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

For a pass with capacity $A$, the terminal vertex degrees bound active
quadruples by $nL^3/4$. Each of at most $2nL^2/3$ stored triples has at most
three completions. Hence $Q_4=AmL^3$ bounds all edge-free quadruples.
Comparing seed differences, a disjoint comparison costs one of the two
comparisons per quadruple. For three-term progressions with a given midpoint,
two distinct endpoint pairs give another quadruple whose sum fixes that
midpoint. Thus the total difference excess is at most $|S|+3Q_4\le V=4Q_4$.
In the full vertex set, the graph edges add at most $3(401m)^2L$
quadruples. The sum energy is at most
$2|U|^2+3|U|+12e_4(U)\le39(401m)^2L$, using $L^2\le m$ and $L\ge12$.
Cauchy–Schwarz over sums $2a$ then bounds the ordered progressions by
$P=2^{16}m^{3/2}\sqrt L$, since $39\cdot401^3\le2^{32}$.
This common bound for $P$ works in the second pass with capacity 2 as well.
[Difference excess, energy and window, (3)–(5)](../upper-deletion-sharper/NOTES.md)

Put $s=25/2$ and take $R=n'/12\ge s$. When there are at least $sm/R$
outsiders, integrality permits choosing exactly $\lceil sm/R\rceil$.
Here $m\ge2R$ gives $1\le m/(2R)$, so $|B'|\le13m/R$ even when $sm/R$
is nonintegral. Hence $2|B'|J\le26mJ/R\le h^2m=H^2$.
For distinct integer isometries $g_1,g_2$, the sets $g_1(S),g_2(S)$ meet
in at most $J$ points because the relative map is a nonzero translation or a reflection.
Completions at a fixed graph edge prescribe a sum or a nonzero signed
difference of the remaining seed points. These are the two uses of the
multiplicity input in (7).

In detail, marking $\lceil H\rceil$ outsiders per heavy map and applying
Cauchy–Schwarz bounds the inverse-closed list by $4|B'|/H$ maps. Pairwise
intersections set aside at most $8|B'|^2J/H^2$ outsiders. A remaining
outsider has at most one listed partner map. There are at most six orders per
progression, 24 per edge-free quadruple and $3J$ possible completions at a
fixed edge. In a crossed-edge comparison the crossed edge and sign determine
the isometry. An unlisted map gives fewer than $H$ choices. The two crossed
edges, two signs and two incidences charged give the allowance $8H$ per
edge. After these removals, a surviving distance avoids seed differences and
has at most two occurrences because the listed map determines its partner. In (8)
the seed uses both orders, contributing $2V$ for the excess and $|S|$ on
the diagonal. The decreasing kernel has
$\sum_{d\ge1}W(Rd/M)\le M/(2R)$. [Packing and energy, (7)–(8)](../upper-deletion-sharper/NOTES.md)

Multiplying the discarded counts by $R^2W(0)/m^2$ gives the three contributions
below, with $W(0)=25/8$ factored out.

| Source | Upper contribution divided by $W(0)$ |
|---|---|
| Outsiders set aside, each incident with at most $9m/8$ seed points | $8\cdot13^2(9/8)J/h^2=1521J/h^2$ |
| At most $13mL/R$ edges, each costing $1+300J+8H$ | $13RL((1+300J)/m+8h/\sqrt m)$ |
| $48P+100Q_4+2V+\lvert S\rvert$ | $R^2(48\cdot2^{16}\sqrt{L/m}+A(108L^3+1)/m)$ |

These give exactly $E(R)=C_0+C_1R+C_2R^2$. For the geometric lower bound,
common-offset rounding preserves the two-tent kernel in expectation. On the
mesh its matrix is a positive diagonal plus a length-72 window Gram matrix.
Expanding the square around the certified charges in (10) gives (9) for
every center. The integer replay covers 254,581 reflected cases in 23,035
blocks, including 721 extensible cases. At a constant-charge cut each new
node adds $1/12$ to the energy and to the budget, so the bound covers the
unbounded lengths required here. Since $R|B'|/m\ge s$ and $W\ge0$,
the left side of (8) dominates the average of (9). Substitution of seed
mass $R|S|/m$ gives the finite incidence inequality
$2R|S|/m-R+2+1/50\le R+E(R)$.
[Two-tent inequality and extension, (9)–(10)](../upper-deletion-sharper/NOTES.md)

## 3. Both refinement passes

In table order, the exponent pairs $(\log_2 L_2,-\log_2\eta)$ are
$(27,13),(30,14),(44,20),(63,30),(95,45)$. Every row uses
$L_1=2^{18}L_2$, $h_1=2^{12}$, $h_2=2^{11}L_2$ and $H_i=h_i\sqrt m$.

Write $\rho=95916630466254390831/10^{20}$, $\kappa=c\rho$ and
$k=\lceil\kappa m\rceil$. Squaring the two neighbors gives
$\rho^2\le q<(\rho+10^{-20})^2$. At each base row
$q<\kappa\le1-1/m_0$, so $\lceil qm\rceil\le k\le m$ for every
$m\ge m_0$. It suffices to cover targets of exactly $k$ points since
every larger Sidon set contains one.

In pass one, $S=I\setminus F_1$ is Sidon, so $J=2$ and
$|S|/m\ge\kappa-f_1\ge q$. If $|U_1\setminus S|\ge m$, (2) applies at
$R=s$ and its left side is at least $s+1/50$, because $s(1-q)=1$.
The $E_1(s)$ column rules this out. Each realized first output
therefore has $|F_1\cup U_1|=k+|U_1\setminus S|<k+m\le2m$.
Starting the second pass on this entire union preserves every target.
Only $F_2$ is subtracted from the eventual surviving target, while both
records are charged in the enumeration.

For the second graph take a maximum independent $S$, put $x=|S|/m$ and
$t=|U\setminus S|/m$. Dropping graphs with $\alpha+|F_2|<k$ leaves
$x\ge\kappa-f_2\ge q+\eta$. In the window bound (5) set $D=\eta m^2/2$.
The excess numerator is at most $Am+2V=Am(1+8L^3)$, so
$x^2\le(1+\eta/2)(1+Am(1+8L^3)/D)\le(1+\eta/2)^2$ by the checked
window condition. In particular $x\le9/8$.

Now $\lambda=1-x+\eta\in[\eta/2,\delta]$. The rounded
$R=\lceil12/\lambda\rceil/12$ satisfies $s\le R\le2/\eta+1/12\le R_*=3/\eta$
and $1\le R\lambda\le1+\delta/12$. If $t\ge s\lambda$, then $tm\ge sm/R$.
The left side of (2) is at least
$R+2\eta R+1/50-\delta/6=R+2\eta R+1/150$.
The two strict endpoint checks, with $J=3L_2^2$, apply throughout
$[0,R_*]$ by convexity of $E_2(R)-2\eta R$. The endpoint at zero is
an evaluation of this polynomial. This contradiction yields
$t<s\lambda$, or $x+\delta t<1+\eta$. The row verifier also checks
$L_i^2\le m_0$, $2R_*\le m_0$ and $26J_i\le h_i^2$ before using (2).

## 4. Tail, enumeration and exact host size

For each fixed graph, set $T=|U|-\alpha$ and let $X$ be its surviving
independence number under independent retention with probability $q$.
With $A_y=1+q(y-1)$, tilting by $y^{|U_{\rm surviving}|}$ changes the
retention probability to $qy/A_y$. Substituting $1/y$ into the graph
cover-number moment bound gives the factor
$A_y^2-(1-1/y)(qy)^2=1+(1-\delta^2)(y-1)$. The resulting independence
moment has exponents $2\alpha-|U|=\alpha-T$ and $|U|-\alpha=T$.
Bernoulli's inequality gives
$1+(1-\delta^2)(y-1)\le A_y^{1+\delta}$ for $y\ge1$ because
$q(1+\delta)=1-\delta^2$. Applying this to the nonnegative exponent $T$
gives $\mathbb E y^X\le A_y^{\alpha+\delta T}\le A_y^{(1+\eta)m}$,
including graphs with $\alpha<T$. [Graph exponential moment, Lemma 2](../upper-threshold/NOTES.md)

For $v\ge0$, the tilted Bernoulli success probability is at least
$q>1/2$, so the second derivative of $\log A_{\exp v}$ is at most
$q(1-q)$. Its value and first derivative at zero are $0,q$.
A surviving target forces $X\ge(\kappa-f_2)m$. Taylor's upper bound and
Markov give log probability at most
$m[-zv+q\delta(1+\eta)v^2/2]$, where $z=\kappa-f_2-q(1+\eta)>0$.
Substituting $v=z/[q\delta(1+\eta)]$ gives $-mD_*$ with exactly (4).
All the pairs are fixed before the random host is drawn, so the union
bound requires no independence between pair events.

With $M=\lfloor N/q\rfloor$, the binomial mass ratio at $j$ and $j-1$ is
$(M-j+1)q/[j(1-q)]$. It reaches one or more exactly for $j\le(M+1)q$.
The floor gives $N<(M+1)q\le N+q<N+1$, making $N$ a mode of mass at
least $1/(M+1)$. Taking logs of the fingerprint count, both record counts,
and this mode cost gives (5) because $\log(M+1)\le3\log m$ for $m\ge2$.
Its strict inequality $K<D_*$ puts the union probability below the mode
mass. Some host therefore has exactly $N$ points and avoids all $k$-point
targets. Its largest Sidon size is at most $k-1<\kappa m\le c\sqrt N$,
and $N\le M\le2N$. Finally $\lfloor N/q\rfloor\ge2^B$ is equivalent to
$N\ge\lceil q2^B\rceil$. The checker evaluates the cutoff and the preceding
integer for each row. [Exact-size lemma](../upper-deletion-constant/NOTES.md)

For the arithmetic, the verifier sums the first 20 odd terms of
$2\operatorname{atanh}((n-1)/(n+1))$ for $n=2,3$. With
$u=(n-1)/(n+1)$ the omitted tail lies between zero and
$2u^{41}/[41(1-u^2)]$. It uses the upper $\log2$ and the lower $\log3$
in $\log(2^l/12)=(l-2)\log2-\log3$. For the cost
$K=K_{\rm fixed}+4p\log m$, it checks the sign of $D_*-K_{\rm fixed}$
and cubes the comparison with $4p\log m$ in rational arithmetic.
Integer square-root ceilings bound $H$ and $P$ in the *numerators* of
(7), with the exact $H^2=h^2m$ in its denominator. With fixed levels the
true incidence terms are constant or decrease as $m$ grows, and the window
improves. The varying cost terms $(\log m)^{4/3}m^{-1/3}$ and $(\log m)/m$
decrease for $\log m>4$. This extends each strict check to every larger host.

The diagnostic for the previous proof also agrees. Substituting
$m=2^{256}$ into its formulas gives $L=2^{30},H=2^{210},J=2^{179}$.
Then $28mJ/H^2=917504$, $f=32\cdot401/L>0.0000119$, and
$2000f>0.0239>1/150$. Even $f$ exceeds that proof's tail budget
$10^{-8}/[8(1-(23/24)^2)]$. The outer and mode costs fit the old budget,
the seed window passes, and the mean gap conditional on the old width
exceeds $10^{-4}$. These failed sufficient comparisons concern the old
parameters. [Earlier finite calculation, §5](../upper-deletion-sharper/NOTES.md)

## 5. Scaling and the limiting rate

Let $u=2^j$, $v=2^{\lceil\log_2(j+1)\rceil}$, so $j+1\le v\le u$.
The scale factors for $m_0,L_i,h_1,h_2,\eta$ are respectively
$u^{10}v^4,u^2v,1,u^2v,1/u$. Each record fraction becomes
$f_i/(u^2v)\le f_i/u$, whereas $\kappa'-q=(\kappa-q)/u$.
This preserves both record margins and gives $z'\ge z/u$ and
$D_*'\ge D_*/u^2$. The upper constraint on $k$ persists since $\kappa'$
decreases and $m'_0$ grows.

| Term of the incidence bound | Pass one factor | Pass two factor |
|---|---:|---:|
| $J/h^2$ | $1$ | $1$ |
| $L/m_0$ | $u^{-8}v^{-3}$ | $u^{-8}v^{-3}$ |
| $LJ/m_0$ | $u^{-8}v^{-3}$ | $u^{-4}v^{-1}$ |
| $Lh/\sqrt{m_0}$ | $u^{-3}v^{-1}$ | $u^{-1}$ |
| $\sqrt{L/m_0}$ | $u^{-4}v^{-3/2}$ | $u^{-4}v^{-3/2}$ |
| $L^3/m_0$ | $u^{-4}v^{-1}$ | $u^{-4}v^{-1}$ |
| $1/m_0$ | $u^{-10}v^{-4}$ | $u^{-10}v^{-4}$ |

In particular the window numerator normalized by $m_0$ falls by at
least $u^4$, enough for the $u^{-2}$ change in $\eta^2$. The first error
at $s$ cannot increase. In pass two, $R_*'=uR_*$ cancels at most the
$u^{-1}$ in the linear and $u^{-2}$ in the quadratic coefficients, and
$\eta'R_*'=\eta R_*$. Both strict endpoint comparisons persist. Also
$L_i^2/m_0$ scales by $u^{-6}v^{-2}$, $R_*/m_0$ decreases, and the
heavy-map condition retains its original ratio.

The increase in each record logarithm is at most $3j\log2$.
Since $1+\log(L_i/12)\ge3\log2$, its factor is at most $1+j\le v$.
The record costs therefore fall by at least $u^2$.
For the outer and mode costs, $\log m'_0/\log m_0\le1+14j/b\le u$ as
$b\ge14$. Hence the sampling term scales by at most
$u^{4/3}u^{-10/3}=u^{-2}$ and the other host logarithms by at most
$u^{-9}$. This proves $K'<D_*'$ for every $j$, including $j=0$.

The integer cutoff is now
$\lceil q2^{B+20j+8\lceil\log_2(j+1)\rceil}\rceil$. The strict
coefficient is $\kappa'/\sqrt q=\sqrt q+(\kappa-q)/(u\sqrt q)$.
For any rational $d>\sqrt q$ one can choose $j$ by the rational test
$(q+(\kappa-q)/2^j)^2\le qd^2$. For example, the $24/25$ row passes
this test at $j=37$ for $d=0.95916630466255$, giving exponent $1130$.
Finally the largest admissible $j$ has $j=O(\log N)$ and its successor
gives $N<q2^{B+20(j+1)+8\lceil\log_2(j+2)\rceil}=O(2^{20j}(j+2)^8)$.
Taking twentieth roots gives the claimed
$O(N^{-1/20}(\log N)^{2/5})$ upper error.

## Reproduction and sources

Run from the repository root with Python 3.10 or later.

~~~sh
python3 -B experiments/erdos530/upper-sharper-threshold/verify_rows.py
python3 -B experiments/erdos530/upper-sharper-threshold/verify_rows.py --stage 37
python3 -B experiments/erdos530/upper-large-deficit/check.py
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-deletion-sharper/check.py
~~~

The first two commands use the standard library. The last command uses
NumPy for the inherited grid certificate. I also replayed the two alternate
geometric checks. [Outer-row verifier](../upper-large-deficit/verify_independent.py) · [Two-tent verifier](../upper-deletion-sharper/verify_sharper.py)

The interval fingerprint and random-host argument originate in Phal and
Gemini's upper bound. On the lower side, Bailleul and Riblet give
$1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof
of $2/(3\sqrt3)$ in the available copies, followed by Park's independent
proof. I checked these attributions against the local sources. The wider
literature was unavailable offline.
[Phal and Gemini, §§3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
