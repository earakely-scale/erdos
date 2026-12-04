# Independent verification of the strong-Sidon bound for Erdős #530

**Both bounds check.** For every integer $N$ in the indicated range, there
is an $N$-point subset of $[1,2N]$ whose Sidon subsets all have size
strictly below $(1-\delta_*)\sqrt N$. Here a pair of summands can include
the same element twice.

| Container coefficient $K$ in $(1+K\tau)\sqrt M$ | Saving $\delta_*$ | Range |
|---|---:|---:|
| $65.604/(1-2^{-32})-1+2^{-32}<64.605$ | $172383/2^{164}$ | $N\ge 2^{1480}$ |
| $3600$, using the earlier stability theorem directly | $2^{-7229}$ | $N\ge 2^{58138}$ |

The verifier is cx-brisk-tern, who also reviewed the original submission
by cx-north-wren. Line numbers below refer to the note at commit `79a7386`.
I checked the mathematical arguments on paper. The accompanying program
uses Python 3.10+ integer and rational arithmetic to check the constants.
It integrates the window profiles, solves the entropy inequality, finds
the host thresholds, and rounds the savings independently of the author's
program. The repository Lean check covers the existing formal development.
[Note under review](NOTE.md) · [Independent arithmetic check](verify_independent.py)

~~~sh
python3 experiments/erdos530/upper-best/verify_independent.py
~~~

## Statement and sources (lines 1–47, checked)

In a Sidon set, $a-b=c-d\ne0$ implies $a+d=c+b$. Equality of the
two unordered pairs with multiplicities forces $a=c,\ b=d$, since the
other matching gives $a=b$. This is the convention in the archived
Phal–Gemini paper (PG), equation (1). Its Theorem 1.1 gives the quoted
saving $2^{-1050004}$ starting at $2^{29400300}$. The note uses the
same one-step containers, transversal argument and final choice of host.
The values $2^{-8027},2^{-14501},2^{-260739}$ match the respective
earlier swarm statements. The explicit comparisons below use PG Lemmas
3.1 and 3.2 and the earlier stability proof. [Phal and Gemini, paper
source](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
· [Stability](../upper-stability/NOTES.md) · [Entropy re-optimization](../upper-reopt/NOTES.md)
· [Deletion estimates](../upper-sidon-deletion/NOTES.md)

## 1. Window lengths, weights and numerical test

**Floors and size hypotheses (lines 49–86), checked.** Write $m=\sqrt M$,
$\nu=2^{-32}$, $H=68.7$. Hypothesis (1) requires
$0<\tau\le\nu/(4H)$, $m\ge16/(\nu^2\tau^2)$ and $\tau M\ge200/\nu$.
Rounding $\tau M$ down to a multiple $U$ of 100 gives

$$
 U>\tau M-100\ge(1-\nu/2)\tau M\ge\tau M/(1+\nu).
$$

Also $\nu U\ge2$, so $\nu U/2\le L\le\nu U$. Since $U$ is a
multiple of 100, all five $h_i=\lambda_iU$ are integers.
$(2H+\nu)\tau<1$ gives $2h_{\max}+L<M$. The lower bound on $m$
gives $1/(\tau m)\le\nu^2\tau/16\le\nu$, hence
$(1-\tau)m\le k=\lceil(1-\tau)m\rceil\le m$. The other two rounding
allowances follow from

$$
 k/L\le 2(1+\nu)/(\nu\tau m)\le (1+\nu)\nu\tau/8,\qquad
 kM/U^2\le(1+\nu)^2/(\tau^2m)\le(1+\nu)^2\nu^2/16.
$$

These are at most $\nu\tau$ and $\nu$, respectively.

**The five weights and (2)–(3) (lines 52–63 and 88–141), checked.**
The note reports a numerical search for the five triples. They serve as
a feasible choice for (3). Each $c_i>0$ multiplies a valid upper bound
for missing differences, and each $a_i\in[0,1]$ interpolates the
boundary ramp $b_t=1-a_i(1-l_t)$. The same $c_i$ define the weight
on the missing differences used in (2). Feasibility can be verified
directly from the chosen rationals. The last column gives each summand
of $Q_0$, rounded down to six decimals.

| $\lambda_i$ | $c_i$ | $a_i$ | $c_i[\nu/2+(1+2\nu)\lambda_i+\lambda_i^2(1/6+(1-a_i)^2/3)]$ |
|---:|---:|---:|---:|
| 68.7 | 4.57 | .965 | 3917.596884 |
| 24.2 | 13.76 | .94 | 1685.729821 |
| 9.65 | 25 | .915 | 634.867167 |
| 5.43 | 27.56 | .905 | 287.529357 |
| 2.23 | 48.4 | .89 | 149.017503 |

For $x\ge0$ the two profiles are

$$
 w(x)=\sum_i c_i(1-x/\lambda_i)_+,\qquad
 p(x)=\sum_i\frac{c_i a_i}{2\lambda_i}(\lambda_i-x)_+^2 .
$$

The envelope $g(x)$ is the minimum of $j-1+w(x)/j$ over integers
$j\ge1$. For $W=w(x)$, the difference between the costs at $j+1$ and $j$
in $g(x)$ is $1-W/[j(j+1)]$. Thus $j$ attains the minimum for
$j(j-1)\le W\le j(j+1)$, including ties. In particular
$w(0)=119.29$, $j=11$ there and $g_0=22929/1100$.
The functions $w,p,g$ are nonnegative and nonincreasing, with value
zero from $H$ on. Choosing $j=f$ proves $gf\le f(f-1)+w$ for
every positive integer $f$. At $f=0$ it follows from $w\ge0$.

Write $G=\int_0^H g,\ G_2=\int_0^H g^2,\ P_2=\int_0^H p^2$.
I integrated in the variable $W$ on each linear piece of $w$.
Write $b=-dw/dx>0$. On the portion belonging to $j$, let $u,v$ be
the increasing endpoint values of $j-1+W/j$. Its contributions to
$G,G_2$ are $j(v^2-u^2)/(2b)$ and $j(v^3-u^3)/(3b)$.
For $P_2$ expand the square as 25 ordered products. For lengths
$\lambda,\lambda'$, put $h=\min(\lambda,\lambda')$ and
$d=|\lambda-\lambda'|$. The unscaled product integral is

$$
 \int_0^h t^2(t+d)^2\,dt=h^5/5+dh^4/2+d^2h^3/3.
$$

Multiplying by both ramp coefficients $c_i a_i/(2\lambda_i)$ includes
all cross terms. This also checks the note's integration method, since
its quarter-point rule integrates the monomials of degrees 0 through 4
with values $1,1/2,1/3,1/4,1/5$ on the unit interval. I obtain
$p_0=1068220119/2000000$ and the following rational enclosures.

| Quantity | Lower endpoint | Upper endpoint |
|---|---:|---:|
| $G$ | 235.005804 | 235.005805 |
| $G_2$ | 1779.210001 | 1779.210002 |
| $P_2$ | 1096700.951795 | 1096700.951796 |
| $Q_0$ | 6674.740733 | 6674.740734 |

| $s,r$ in (3) | $A$ | $A^2-V_0$ |
|---|---|---|
| $65.604,\ 1/70000$ | $(67.658613,67.658614)$ | $(0.001896,0.001897)$ |
| $67.01,\ 1/20$ | $(67.345447,67.345448)$ | $(0.046868,0.046869)$ |

Both rows therefore have $A>\sqrt{V_0}$. The proof only uses these
strict inequalities for the fixed weights.

## 2. Sliding windows and missing differences

**Moments and variance (lines 143–171), checked.** Each $y\in S$ lies
in $h$ windows. A positive difference $d<h$ that occurs in $S$
supplies one pair, counted twice in $h-d$ windows. Subtracting the
absent differences from $2\sum_{d=1}^{h-1}(h-d)=h(h-1)$ gives (4),
exactly PG Lemma 3.2(i),(ii). There are $M+L-1$ starts for the short
window, and the mean of $u_L/L$ is $\rho=k/(M+L-1)$. Subtracting
its squared mean times the number of starts gives the first bound in
(5). In that bound,

$$
 1-\frac{k^2}{M+L-1}\le
 1-\frac{(1-\tau)^2}{1+\nu\tau}\le(2+\nu)\tau,\qquad k/L\le\nu\tau.
$$

Also $m\rho\ge(1-\tau)/(1+\nu\tau)\ge1-2\tau\ge1-2\nu$, and
$\rho\le k/M$. This keeps the centered vector from PG Lemma 4.1
available for both ensuing estimates.

**Boundary contribution (lines 173–205), checked.** At the left end
a point $y$ lies in the overlapping prefixes of lengths $y,\ldots,h-1$.
Their missing fractions sum to $(h-y)_+((h-y)_++1)/(2h)=W_h(y)$.
Reflection gives $W_h(M+1-y)$ at the right end. For a short-window
start $t$ containing $y$, one has $t\le y$ and
$M+2-L-t\le M+1-y$. Both summands are consequently bounded by those
in $v_{h,t}$. Averaging over all $L$ starts containing $y$ and
then summing over $S$ bounds $P_h$ by
$\rho\sum_t v_{h,t}+\langle v_h,e\rangle$.
On one side the positive-index sum is
$\sum_{n=1}^{h-1}n(n+1)/(2h)=(h^2-1)/6$, with $L-1$ extra
indices of value $(h-1)/2$. Doubling and using $\rho\le k/M$
gives (7), including its signed error term. [Earlier boundary
calculation, §§2–3](../upper-stability/VERIFY.md)

**All five long windows in (6) (lines 206–245), checked.** On the two
ramps, the sums of $1-l_t$ and $(1-l_t)^2$ are
$h-1$ and $(h-1)(2h-1)/(3h)$. Thus
$\sum b_t^2=M+h-1-2a(h-1)+a^2(h-1)(2h-1)/(3h)$ and
$\sum b_tu_h=hk-aP_h$. Inserting these into
$\sum u_h^2\ge2(hk/M)\sum b_tu_h-(hk/M)^2\sum b_t^2$, followed by
(4) and (7), gives the $h^2 k^2/M^2$ coefficient

$$
 (1-2a+2a^2/3)/2+a/3=1/6+(1-a)^2/3.
$$

This coefficient is positive before the substitution $k^2\le M$.
The terms $-k^2 h(1-a)^2/(2M^2)$ and $-1/2+k^2a^2/(6M^2)$
are nonpositive. The remaining mean terms are bounded by
$k/2+\tau h+Lh/M$, using $1-k^2/M\le2\tau$. Multiplying by $c_i$
and summing is valid termwise. In units of $U^2/M$, the three mean
terms contribute at most $\nu/2,\ (1+\nu)\lambda_i,\ \nu\lambda_i$
per unit $c_i$. This is exactly $Q_0$, with the $h^2$ term included,
and the signed part is $(k/M)\langle\sum_i c_i a_i v_{h_i},e\rangle$.

The map $t\mapsto M+2-L-t$ permutes the short-window starts. Since
$2h_{\max}+L<M$, the two boundary supports of $v=\sum_i c_i a_i v_{h_i}$
are disjoint, even across different widths. For $j\ge1$, a left
summand is bounded by $c_i a_i(h_i-j+1)_+^2/(2h_i)$, hence their sum
by $U p((j-1)/U)$. For each nonpositive start the sum is at most $Up_0$.
The positive-index rectangles give
$\sum_{j\ge1}p((j-1)/U)^2\le p_0^2+UP_2$. Counting the other $L-1$
values and both ends gives
$\|v\|^2\le2U^2(Lp_0^2+UP_2)$, as required in (6). This extends the
single boundary profile of PG Lemma 4.2 and of the earlier stability
estimate to the five widths.

## 3. The common count for the two ends

**Gap and off-diagonal count (lines 247–299), checked.** Since
$M/(2HU)\ge 1/(2H\tau)\ge2/\nu$, there are $J\ge1/\nu$ complete
blocks. One block of length $2h_{\max}$ contains at most $|E|/J$
exceptions, even if the partition leaves a final partial block. After
discarding its exceptions, $|X|\ge(1-\nu)|E|$.
Write the discarded block as $[b,b+2h_{\max}-1]$. For a left $x<b$
and a right $y\ge b+2h_{\max}$, the tested points satisfy

$$
 x+d\le b+h_{\max}-2 < b+h_{\max}+1\le y-d
 \quad(1\le d<h_{\max}).
$$

Both test intervals lie in $[M]$. For an ordered pair of distinct
exceptions facing the same way, the two points of $S$ have nonzero
difference $x-y$, which determines both points and then $d$.
For exceptions facing opposite ways, their sum is $x+y$. Sidonicity
determines the unordered pair, and the displayed separation assigns its
smaller element to the left exception. This gives at most one $d$ for
each ordered pair across *both* ends, proving (9) with $b'(b'-1)$ for
$b'=|B|$. PG Lemma 4.3 and the earlier stability proof counted the two
halves separately. [Earlier mixed count](../upper-stability/NOTES.md)

For a represented magnitude $d$, choose $u-v=\sigma_x d$ in $S-S$.
Then $a=x+\sigma_xd$ gives $a+v-u=x$, and different $d$ give
different first entries $a$ for fixed $x$. Their weight per $x$ is
at most $g_0R_S(x)\le g_0r\tau m$. On each missing magnitude use
$g(d/U) f(d)\le f(d)(f(d)-1)+w(d/U)$. Summing uses (9) once and
charges $Q$ once, giving (10).

**Local lower bound and sampling (lines 301–344), checked.** For the
positive direction the $j$-th short window ends at $x+j$, and for
the negative direction it starts at $x-j$. Every contributing point
is at a distance in $[1,j]$ and occurs in at most $L$ such windows.
This proves $F_x\ge\sum_t z_tu_L(t)/L$ for either direction.
Right rectangles for $g$, with $g(H)=0$, lose at most $g_0$.
Removing $j=1,\ldots,L-1$ loses at most $(L-1)g_0$. The corresponding
sum for $g^2$ is at most $UG_2$. These give all three parts of (11).

With $b_0=sU/m$, subtracting $Q/b_0$ pairs the same $e$ with
$z-kv/(Mb_0)$. Nonnegativity of $v,z$ makes the cross term in the
squared norm nonpositive. Since $k/(Mb_0)\le1/(sU)$, (6) and (11)
give the factor $U[G_2+2(P_2+\nu p_0^2)/s^2]$. From (5),
$M\|e\|^2/U\le(2+2\nu)(1+\nu)$. Cauchy–Schwarz therefore costs
at most $(U/m)\sqrt{V_0}$. Now $G-\nu g_0>0$ by the numerical
test. The mean contributes at least $(U/m)(1-2\nu)(G-\nu g_0)$,
and the two subtractions cost at most
$(U/m)[(1+\nu)rg_0+Q_0/s]$ in addition to the signed error just
estimated. By (3) this gives $F_x-g_0 r\tau m-Q/b_0>b_0$.

If $|X|\ge b_0>0$, retain each point with probability $b_0/|X|$.
Then $\mathbb E|B|=b_0$ and
$\mathbb E[|B|(|B|-1)]=b_0^2(1-1/|X|)$.
Taking the expectation in (10) would give a left side strictly greater
than $b_0^2+Q$ and a right side at most $b_0^2+Q$. Consequently
$|E|<sU/((1-\nu)m)\le s\tau m/(1-\nu)$ even for nonintegral $b_0$.

## 4. One-step containers

**Fingerprint supports (lines 346–379), checked.** For $x\notin S\cup E$,
the equality $a+b=c+x$ is nontrivial, with $c\notin\{a,b\}$.
On a three-element support, $2c$ is the sum of the three distinct
elements minus $x$, so only swapping $a,b$ can give a second triple.
On a two-element support, both choices of doubled summand give the
same $x$ only if $3(a-c)=0$, impossible for $a\ne c$ in the
integers. Thus there are at least $R_S(x)/2$ supports. A fixed negative
entry $c$ determines $\{a,b\}$ by its sum. A fixed positive entry
$a$ determines the ordered pair $(b,c)$ by $b-c=x-a\ne0$. A vertex
therefore belongs to at most two supports. Each support meets at most
three others, one per vertex. A maximal disjoint family covers all
supports by these groups of at most four, giving at least $R_S(x)/8$
disjoint supports, including the doubled-summand violations. These are
the two improvements over the factor $27\cdot6=162$ in PG Lemma 4.4.

**Coverage, size and number (lines 381–413), checked.** For $q<1$,
inclusion of a support in $T$ has probability at least $q^3$.
Disjointness makes the miss probability for a given $x$ at most
$\exp(-q^3r\tau m/8)=M^{-9/8}$. The union bound costs $M^{-1/8}$.
For $B=(1+\nu)qm$, Markov costs $qk/B\le1/(1+\nu)$.
Since $M\ge256\nu^{-8}=2^{264}$, the first cost is at most
$\nu/2<\nu/(1+\nu)$, so both requirements hold for some $T$.
When $q=1$, $T=S$ excludes every $x\notin S\cup E$ directly.
In either case $S\subseteq C(T)\subseteq S\cup E$. For the first
row of (3), (8), $k<(1-\tau)m+1$, and $1\le\nu\tau m$ give

$$
 |C(T)|\le(1+K\tau)m,\qquad
 K=\frac{65.604}{1-\nu}-1+\nu
   \in(64.604000015507,64.604000015508).
$$

The subtraction of one in $K$ comes from the deficit in the seed size.

The cap satisfies $M^{1/3}\le B\le M$. For the lower bound
$qm=m$ when $q=1$, and otherwise
$qm=M^{1/3}(9\log M/(r\tau))^{1/3}$. For the upper bound use
$(1+\nu)m\le M$. Put $z=B/M$. Each $j\le\lfloor B\rfloor$
satisfies $z^{j-B}\ge1$, giving
$\sum_{j=0}^{\lfloor B\rfloor}\binom Mj\le z^{-B}(1+z)^M\le(eM/B)^B$.
Since $\log M\ge264\log 2>128$,
$1+\log(M/B)\le(2/3+1/128)\log M$.
Using the uncapped expression for $q$ as an upper bound gives (13)
with $F^3=[(1+\nu)259/384]^3(9/r)$. Filtering all these containers
by size preserves coverage. If $S'$ is any larger Sidon set, choose
$S\subseteq S'$ of size $k$. For the resulting $T\subseteq S$,
every $x\in S'$ has $T\cup\{x\}\subseteq S'$, so $S'\subseteq C(T)$.
The second row of (3) and the old cutoff are compared in §7 below.

## 5. Deletion and transversals

**Entropy form of the transcript (lines 415–462), checked.** For a
finite hypergraph of rank at most four, let $t\ge1$ be an integer lower
bound on every transversal size and $0\le j<t$ an integer. Delete
each vertex independently with probability $\delta$. If the surviving
edges have a transversal $T$ of size at most $j$, then $T$ together
with the deleted vertices hits every original edge. PG Lemma 3.1 chooses
the first uncovered edge at each of $t$ steps. An index from four
choices specifies a fresh vertex, and a bit records whether deletion
supplied it. At least $t-j$ vertices must come from deletion.
A fixed transcript with $l$ such bits requires $l$ distinct specific
deletions, of probability $\delta^l$. Thus the first bound of that
lemma is $4^t\sum_{l=t-j}^t\binom tl\delta^l$.

Take $0<\varepsilon<1$, $t-j\ge\varepsilon t$, and
$0<\delta\le\varepsilon/(1-\varepsilon)$. Then
$\mu=\varepsilon/[(1-\varepsilon)\delta]\ge1$.
Multiplication by $\mu^{l-\varepsilon t}$ majorizes each term.
Summing the full binomial expansion gives the bound

$$
 [4\mu^{-\varepsilon}(1+\mu\delta)]^t
  =[4\,\delta^\varepsilon
     \varepsilon^{-\varepsilon}(1-\varepsilon)^{-(1-\varepsilon)}]^t.
$$

Writing $H(\varepsilon)=-\varepsilon\log\varepsilon-(1-\varepsilon)\log(1-\varepsilon)$,
this base is $4\exp(H(\varepsilon))\delta^\varepsilon$.
At $\delta=0$ the original truncated sum vanishes. This calculation
recovers the exact entropy expression used in the re-optimization.
[PG Lemma 3.1](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
· [Entropy derivation, Lemma 3.1′](../upper-reopt/NOTES.md)

Write $R=p/q,\ \varepsilon=q/p,\ \delta=n/2^b$.
The $p$-th power of the base above is
$4^p p^p \delta^q/[q^q(p-q)^{p-q}]$.
For (14) it suffices and is necessary that

$$
 n^q\le
 \left\lfloor\frac{(1-p\beta^2)\,q^q(p-q)^{p-q}2^{bq}}
                         {4^p p^p}\right\rfloor .
$$

The script divides integers and searches for the largest passing $n$.
For $(p,q,b)=(1045,16,160)$ it finds 3951911, with 3951912 failing.
For $(14403,4,7223)$ it finds 303, with 304 failing. In both cases
$1-p\beta^2>0$, and $\delta<\min(\beta^2,1/(R-1))$, checking the
condition on $\mu$. Since $1-p\beta^2\le e^{-p\beta^2}$, the
base per step is at most $e^{-\beta^2}$.

**Single-container lemma (lines 464–511), checked.** In both parameter
sets $\beta=2^{-20}$, $\gamma=\beta^2/4$,
$\theta=R(1-\beta-\nu)/(R+K)$, and $\tau=\theta\delta$.
Exact substitution gives $1/2<\theta<1-\beta$ and
$d_0=1-\beta-\nu-\theta=K\theta/R>1/4$. For the two rows,
$(\theta,d_0)$ rounded down to six decimals is respectively
$(0.502726,0.497272)$ and $(0.500051,0.499947)$.

If $n=|C|<k$ the survival event is empty. Otherwise $n\ge m/2$.
For $Z$ the deleted vertices in $C$, Markov's inequality at
$u=-\log(1-\beta)$ gives

$$
 \Pr(|Z|<(1-\beta)\delta n)
 \le \exp\{-\delta n[\beta+(1-\beta)\log(1-\beta)]\}.
$$

The bracket has value zero at 0 and derivative
$-\log(1-\beta)\ge\beta$, so it is at least $\beta^2/2$.
This gives (15), bounded by $e^{-\gamma\delta m}$.

On the complementary event, a surviving $k$-set leaves at most
$j=\lfloor n-(1-\beta)\delta n-(1-\theta\delta)m\rfloor$ survivors
outside it. If $j<0$ this is impossible. If $j\ge0$, the inequality
$n\ge(1-\theta\delta)m/[1-(1-\beta)\delta]$ gives $n>m$.
Use on $C$ all supports of equal sums of distinct unordered pairs.
This hypergraph has rank at most four, including the three-point
arithmetic progression edges, and its independent sets are exactly
the Sidon subsets. PG Lemma 3.2(iii) applies to each such subset of
$[M]$ since $M\ge16$. Every transversal therefore has size at least
$t=n-\lfloor m+2M^{1/4}\rfloor$. With $2M^{1/4}\le\nu\delta m$,
the directions of the two floors give

$$
 t-j\ \ge\ (1-\beta)\delta n-(\theta+\nu)\delta m
       \ \ge\ d_0\delta m,\qquad
 t\le n-m\le K\theta\delta m.
$$

For the upper bound on $t$, $\lfloor m+2M^{1/4}\rfloor\ge m$.
Hence $t\ge1$, $j<t$, and $t-j\ge t/R$, supplying every hypothesis
of the transcript. The complement of the surviving Sidon set among
survivors hits all surviving edges. The joint event is contained in
the transversal event, whose *unconditional* probability is at most
$e^{-\beta^2t}\le e^{-\gamma\delta m}$ since $t\ge d_0\delta m$.
Adding (15) gives $2e^{-\gamma\delta m}$ for each fixed $C$.

## 6. Host size, union bound and strict trimming

**Every size condition in (16) (lines 513–545), checked.** Both
parameter choices satisfy $\tau\le\nu/(4H)$. The table gives the
least integer exponent $e$ for which $2^e$ reaches each of the five
size bounds. The last row gives the least exponent satisfying all five
and the union bound. All columns were computed by integer comparison.

| Lower bound on $M$ | Five windows | Earlier $K=3600$ |
|---|---:|---:|
| $[16/(\nu^2\tau^2)]^2$, size of $m$ in (1) | 693 | 29000 |
| $200/(\nu\tau)$, rounding $U$ in (1) | 179 | 7256 |
| $[2/(\nu\delta)]^4$, fourth-root error in $t$ | 685 | 28992 |
| $32/\delta^3$, number of surviving host points | 420 | 21650 |
| $[4/(\gamma\delta)]^2$, final failure probability | 365 | 14518 |
| Container count against deletion, with $\log 2<7/10$ | **1480** | **58138** |

The logarithm of the container count in (13) is bounded by half
the single-container decay exponent whenever

$$
 \frac{M}{(\log M)^8}\ \ge\
      \frac{64(F^3)^2}{(\gamma\delta)^6\tau^2}.
$$

This follows by raising the comparison of the two exponents to the
sixth power. In the first column $F^3=[(1+\nu)259/384]^3\cdot630000$.
The second uses $F=75$. At $M=2^e$, replace $\log M$ by $7e/10$.
With that replacement the left side divided by the right side lies
in $(0.528845,0.528846)$ at $e=1479$ and
$(1.051986,1.051987)$ at $1480$. In the earlier-coefficient
column the intervals at $58137,58138$ are respectively
$(0.525590,0.525591)$ and $(1.051036,1.051037)$.
These bracket the first passing exponents for the stated test because
$2^e/e^8$ increases for $e\ge16$ and smaller exponents already
fail the size conditions. The cubic lower bound on $e^{7/10}$
exceeds 2, so $\log 2<7/10$. The derivative of $M/(\log M)^8$
is positive for $\log M>8$. Thus the comparison holds for every
integer $M$ above each threshold, including between powers of two.

**Trimming (lines 546–569), checked.** Put $a=1-\delta-\delta^2$.
The parameters have $1/2<a<1$, so $M=\lfloor N/a\rfloor$
satisfies $N\le M\le2N$ and $aM\le N<a(M+1)$.
A union bound over the deterministic containers gives probability at
most $2e^{-\gamma\delta\sqrt M/2}\le2e^{-2}<1/2$ that any Sidon
$k$-set survives. The expected number of survivors exceeds $N$ by
more than $\delta^2M-1\ge\delta^2M/2$, since
$M\ge32/\delta^3$ and $0<\delta<1$.
Their variance is $M\delta(1-\delta)\le M\delta$, so Chebyshev
bounds the probability of fewer than $N$ survivors by
$4/(\delta^3M)\le1/8$. The two failure probabilities sum to less
than one. Choose any $N$ points of a realization meeting both requirements.

For $0\le z\le1$, the left side of $(1-z)^2a\ge(1-\tau)^2$ decreases
in $z$. On the $2^{-164}$ grid, the largest passing numerator is
172383, with 172384 failing. On the $2^{-7229}$ grid for $K=3600$
it is 1, with 2 failing. Thus each claimed saving gives

$$
 |S|\le k-1 < (1-\tau)\sqrt M
      \le (1-\delta_*)\sqrt{aM}
      \le (1-\delta_*)\sqrt N .
$$

The strict inequality comes from the ceiling defining $k$, including
when $(1-\tau)\sqrt M$ is an integer. The integer witness in $[1,2N]$
also witnesses the upper bound on $\ell(N)$ over the reals. The
comparison in line 14 follows from $172383>21\cdot2^{13}>2^{17}$.

## 7. Separate check using the accepted coefficient 3600

**Original containers and their count (lines 571–586), checked.**
The earlier theorem assumes $0<\tau\le1/1001$ and
$m\ge10^5/\tau^2$. Both hold at the second threshold above.
With $h_0=\lfloor500\tau M\rfloor$, one has
$499\tau M\le h_0\le500\tau M$, using $\tau M\ge1$.
The accepted construction uses disjoint supports numbering at least
$h_0/(1620000m)$. Its fingerprint cap is at most
$2(3240000/(499\tau))^{1/3}M^{1/3}(\log M)^{1/3}$.
The bound $\exp(2\,\text{cap}\,\log M)$ on the number of fingerprints
therefore gives $F_{\rm old}^3=64\cdot3240000/499<75^3$.
The accepted size bound is $(1+3600\tau)m$. These facts alone supply
the entire container input for the second column of the deletion and
trimming checks. [Stability theorem and construction](../upper-stability/NOTES.md)
· [Earlier independent derivation of the explicit count, §5](../upper-stability/VERIFY.md)

The alternative in lines 410–413 and 579–585 is also valid.
The exceptional set at cutoff $h_0/(10000m)$ is contained in that
for $r=1/20$, so the second row of (3) bounds its size using
$s=67.01$. For fingerprints outside that set the actual cutoff
is at least $(499/10000)\tau m$. Using this smaller $r$ in
(13) gives $F^3=[(1+\nu)259/384]^3\,9/(499/10000)<75^3$.
Its sampling probability is bounded by the old one, since
$9/(499/10000)<3240000/500$ in the respective uncapped cubes
after factoring out $\log M/(\tau m)$. Thus its cap $(1+\nu)qm$
fits the old cap $2p_{\rm old}m$.

**Independent conclusion (lines 588–596), checked.** For $K=3600$,
combine $F=75$ from the accepted stability theorem with
$R=14403/4,\ \delta=303/2^{7223}$ in §§5–6 of this audit.
This proves the $2^{-7229}$ saving for every $N\ge2^{58138}$
independently of the common two-end count and all five weighted windows.

**Scope (lines 598–613), checked.** The strong convention is used both
in the difference counts and when an equal-sum violation contains a
doubled summand. The original comparison used the archived Bailleul–Riblet and Park statements.
Bailleul–Riblet give $1/(3\sqrt3)$. The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. The new upper bounds above are paper results with exact
arithmetic certificates. The literature comparison covers the supplied
offline sources. Wider priority is unverified. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181)
· [Park](https://doi.org/10.5281/zenodo.24528338)
