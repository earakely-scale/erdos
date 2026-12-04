# Independent verification of the Erdős #530 upper bound

**Both coefficients check.** For every integer $N\ge 2^{362}$ the $K=96$
covering gives an $N$-element subset of $[1,2N]$ in which every Sidon
subset has size strictly less than $(1199/1200)\sqrt N$. For $N\ge 2^{512}$
the $K=3600$ covering alone gives an $N$-element witness with strict
bound $(44999/45000)\sqrt N$. These are paper proofs with
exact rational checks of the constants. Line numbers refer to the
[audited note](NOTES.md) at commit 072e75f, which sharpened the graph
counts and added the smaller threshold to the version at 7e1fe09.

For $N\ge 2^{512}$, Lean also verifies the $K=96$ witness in $[1,2N]$
and the strict bound on $\ell(N)$ for real sets. The repository theorem
`ErdosSwarm.Erdos530Gap.visible_gap` gives the latter directly. Both
conclusions use only `propext`, `Classical.choice` and `Quot.sound`.
[Lean theorem](../../../ErdosSwarm/Erdos530Gap/Main.lean) · [Reproduce the witness and axiom checks](#lean-check-of-the-witness)

Lines 3–39 use the ordinary Sidon condition, including repeated summands.
An integer witness embeds in the reals with exactly the same equalities of
pair sums, so its maximum Sidon size bounds the guaranteed size $\ell(N)$
from above. Phal and Gemini's theorem gives the same kind of witness with
saving $2^{-1050004}$ for $N\ge 2^{29400300}$. Both covering inputs to the
new argument now have independent verifications. I used their explicit
fingerprint estimates in §4 below. [Phal and Gemini, Theorem 1.1](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex#L82-L125)
· [96 covering](../upper-large-deficit/VERIFY.md) · [3600 covering](../upper-stability/VERIFY.md)

## 1. Graph refinement, lines 41–137

**Checked.** Fix $C\subseteq[1,M]$, $m=\sqrt M\ge81$, $n=|C|\le2m$ and
$L=\lceil m^{1/4}\rceil$. For four ordered points $a<b<c<f$ the only
possible equal pair sums on four distinct endpoints are $a+f=b+c$.
Given three endpoints, the fourth has at most three possible values, one
for each choice of which two of the three to add. In particular the graph
of complementary pairs of quadruples through a fixed pair has maximum
degree three. Its edges have no multiplicities.

Fix a Sidon set $I$. Initially $I\subseteq U=C$. At each query the invariant
is $I\setminus U\subseteq F$, with no graph edge or stored triple inside
$I\cap U$. A negative vertex query removes a point outside $I$. A negative
pair query adds an edge whose endpoints cannot both lie in $I$. This edge
is new since stored triples and active quadruples contain no graph edge.
On a positive answer, move the queried points into $F$. In rules 1 and 2,
each extra removed point completes a forbidden edge or triple with the
query, so it lies outside $I$. In rules 3, 4 and 5, adjoining the query to
any new constraint recovers a forbidden triple or an original quadruple.
Thus $I\cap U$ avoids every new constraint. Taking links before removal
preserves all these complements. A stored triple discarded because it
contains a new edge is already forbidden by that edge.

The degree and insertion counts at lines 95–123 follow from rule priority.

- Before inserting any edge, graph degrees are below $L$. A single edge
  adds one at either endpoint. In a rule 3 batch the increment at $w$ is
  the old triple degree of the pair $\{v,w\}$, less than $L$ by rule 2.
  In a rule 4 batch it is at most three by the completion count.
  As $L\ge3$, the increment is at most $L$ in every case, so the new
  degree is strictly below $2L$. Charge each inserted
  edge to its first removed endpoint, breaking ties in a fixed order, or
  to one endpoint still present at termination. Each vertex receives at
  most its degree at removal or termination. At most $2nL$ edges are inserted.
- Only rule 5 inserts triples. Before its batch the vertex and pair degrees
  in the triple family are below $L^2$ and $L$. At a remaining vertex $w$
  the increment counts active quadruples through $\{v,w\}$, fewer than
  $L^2$ by rule 4. At a remaining pair the increment is at most three.
  The resulting degree bounds are $2L^2$ per vertex and $2L$ per pair.
  Triples charged to removed vertices or left at termination total at most
  $2nL^2$. Each further discarded triple can be charged to an inserted
  graph edge that it contains, costing at most $2L$ per edge. The lifetime
  total of triple insertions is therefore at most $2nL^2+2L(2nL)=6nL^2$.
- Within a batch, reattaching the fixed query to the complement recovers
  the input set, so all complements are distinct. A complementary edge in
  rule 3 is absent because its source triple is stored. A complementary
  edge or triple in rules 4 and 5 is absent because its source quadruple
  is active. Thus each positive batch makes the full number of insertions
  counted below.

| Rule | Charge per positive answer | Upper bound on positive answers |
|---|---|---|
| 1 | At least $L$ distinct neighbors removed | $n/L$ |
| 2 | At least $L$ distinct third points removed | $n/L$ |
| 3 | At least $L^2$ new edges | $2n/L$ |
| 4 | At least $L^2$ new edges | $2n/L$ |
| 5 | At least $L^3$ new triples | $6n/L$ |

Every step removes a vertex or inserts a new edge. An edge persists as
long as both endpoints do and removed vertices never return, so there
are at most $Q=n+\binom n2\le5m^2$ steps. The five bounds sum to
$12n/L\le16n/L$ positive answers, each recording at most two points. Hence
$|F|\le32n/L\le64m^{3/4}$. Given the increasing list of positive step
numbers, answer every unlisted query negatively. The fixed priority and
tie order reconstruct all states, including the stopping time. Pad the
list with zeros to length $\lfloor16n/L\rfloor$. The logarithm of the
number of terminal pairs is at most $(16n/L)\log(1+Q)\le96m^{3/4}\log m$,
using $1+5m^2\le m^3$. The decoded pair for $I$ contains all of $I$ in
$F\cup U$ and its portion in $U$ is independent.

Lean verifies the replay step for the five rules. Given $I\subseteq C$
Sidon and $L\ge3$, `refinement_path` proves that the indices of its yes
answers reconstruct the same pair $(F,G)$, that $I$ follows this pair,
and that $|F|$ is at most twice the number of yes answers.
[Lean proof of the refinement path](../../../ErdosSwarm/Erdos530Gap/RefinementPath.lean)

At termination the rule 5 degree sum bounds active quadruples by $nL^3/4$.
An inactive quadruple in **any** graph independent set must contain a
stored triple. There are at most $2nL^2/3$ such triples and each has at
most three completions. Thus the number of quadruples in the independent
set is at most $n(L^3/4+2L^2)\le nL^3\le16m^{7/4}$, using
$3\le L\le2m^{1/4}$. The bounds include the empty terminal graph.

For the path of each Sidon set, `refinement_accounting` proves
$Lh\le16n$, where $h$ counts the positive answers. It also proves
$4e(J)\le n(L^3+8L^2)$ for every independent set $J$ of that terminal
graph, where $e(J)$ counts its additive quadruples. Dividing by four
gives the estimate used above. [Lean proof of the refinement counts](../../../ErdosSwarm/Erdos530Gap/RefinementCounts.lean)

## 2. Repeated differences and interval windows, lines 139–180

**Checked.** Let $j=|J|$ for a terminal independent set, and let $e$ count
its four-element equal-sum sets. In $\sum_{d>0}\binom{r_d}{2}$ an overlapping
comparison of two positive differences is exactly one three-term progression,
with its common difference fixed. A disjoint comparison on $a<b<c<f$
requires $a+f=b+c$. Each such four-set contributes exactly twice, through
$b-a=f-c$ and $c-a=f-b$. The remaining pairing compares the largest span
to the inner span and cannot give equality.

For a midpoint $u\in J$, write $t_u$ for the number of progressions there.
Two different outer pairs $\{u-d,u+d\}$ are disjoint and have common sum
$2u$. The resulting four-set determines the two pairs by the unique
equal-sum partition and determines $u$ by their sum. Hence
$\sum_u\binom{t_u}{2}\le e$. For integer $t\ge0$,
$1+\binom t2-t=(t-1)(t-2)/2\ge0$, including $t=0,1,2$. Consequently
$$
 \sum_{d>0}(r_d-1)_+\le\sum_{d>0}\binom{r_d}{2}
   =\sum_u t_u+2e\le j+3e\le 50m^{7/4}.
$$
The last step uses $j\le2m$ and $e\le16m^{7/4}$. This accounts for the
three-point collisions omitted from the graph refinement. At $e=0$ the
argument gives at most one progression per midpoint, as in the earlier
[weak-Sidon calculation](../upper-weak/VERIFY.md).

Set $w=m^{15/8}$ and $H(x)=\sum_{a\in J}{\bf1}_{[a,a+w]}(x)$. The support
is contained in $[1,M+w]$. Integrating first $H$ and then $H^2$ gives
$wj$ and $wj+2\sum_{d>0}(w-d)_+r_d$, respectively. Cauchy–Schwarz
bounds the square of the first integral by $(M+w)$ times the second.
The decreasing function $(1-x/w)_+$ has integral $w/2$ on $[0,\infty)$,
which bounds the sum of its values at the positive integers. Each excess
representation has weight at most one. After division by $w^2$ this gives
$$
 \frac{j^2}{M+w}\le 1+\frac{j}{w}+\frac{100m^{7/4}}w
 \le 1+102m^{-1/8},
$$
since $j/w\le2m^{-7/8}$. Write $z=m^{-1/8}$, so $M+w=m^2(1+z)$.
Arithmetic–geometric mean gives $j/m\le\sqrt{(1+z)(1+102z)}
\le1+(103/2)z\le1+52z$. The real width avoids rounding even for nonsquare
$M$. The corresponding discrete window identity for a Sidon set is in
[Phal and Gemini, Lemma 3.2](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex#L372-L409).

Lean proves the interval bound for every $J\subseteq[1,M]$ with
$j+3e\le50m^{7/4}$, counting each ordered quadruple $a<b<c<f$ with
$a+f=b+c$ once. For $M\ge1$ its integer-window argument gives
$j\le m+11m^{7/8}$, which implies the bound with coefficient $52$ used
above. [Lean proof of the interval lemma](../../../ErdosSwarm/Erdos530Gap/Interval.lean)

## 3. Cover numbers and random deletion, lines 182–268

**Checked.** Write $t=\tau(G)$ for the minimum vertex cover size. If
$|U|>2t$, a maximum independent set $J$ has $|J|=|U|-t>t$ and all its
neighbors belong to its $t$-point complement. Choose an inclusion-minimal
$A\subseteq J$ with $|N(A)|<|A|$ and put $B=N(A)$. For any $a\in A$,
every subset $X$ of $A\setminus\{a\}$ has $|N(X)|\ge|X|$ by minimality.
Its full neighborhood lies in $B$, so Hall's theorem applies in the
bipartite graph from $A\setminus\{a\}$ to $B$. The matching has $|A|-1$
edges. This forces $|B|=|A|-1$ and saturates $B$.

Any cover of $G-a$ uses at least $|B|$ vertices in
$(A\setminus\{a\})\cup B$, one on each matching edge. Replace its vertices
there by all of $B$. The replacement covers every edge incident to $A$,
including the restored vertex $a$, and every edge incident to $B$.
It keeps the old cover on the rest of the graph and never increases its
size. This gives $\tau(G)\le\tau(G-a)$, while restricting any cover gives
the reverse inequality. Repeating down to at most $2t$ vertices yields
an **induced** $G[W]$ with $\tau(G[W])=t$. This also handles an isolated
$a$ (empty matching) and $t=0$ (take $W=\varnothing$).

In vertex-cover terminology $(A,B)$ is a crown. Removing both sides of the
crown would charge $|B|$ to the cover, since one may take all of $B$. The
usual Nemhauser–Trotter $2k$ kernel also gives a size bound for a residual
instance whose parameter can decrease. Deleting only $a$ in the argument
above proves the equal-cover-number property needed here.

Lean also verifies this graph lemma by choosing a minimal induced subgraph
with cover number $t$. Each of its vertices then belongs to a minimum
cover, and the union of those covers has at most $2t$ vertices.
[Lean proof of the vertex-cover lemma](../../../ErdosSwarm/Erdos530Gap/Kernel.lean)

Fix one such $W$ for each graph **before** sampling $D$. A cover $T$ of
$G[U\setminus D]$ produces the cover $(T\cap W)\cup(D\cap W)$ of $G[W]$.
It follows pointwise that $\tau(G[U\setminus D])\ge t-|D\cap W|$.
Subtracting this from $|U|-|D\cap U|$ bounds the surviving independence
number by $\alpha-|D\cap(U\setminus W)|$, where $\alpha=|U|-t$.
The Lean theorem `exists_deletion_kernel` chooses one $W$ that works for
every deletion set and every surviving independent set. [Lean proof of the pointwise bound](../../../ErdosSwarm/Erdos530Gap/DeletionKernel.lean)

For each deletion outcome a largest surviving Sidon set follows some
§1 transcript. Counting all of its possible recorded points by $|F|$
gives $X_C\le\max Y$, with $Y=|F|+\alpha-|D\cap(U\setminus W)|$.

For a fixed pair $\mathbb EY=|F|+\alpha-\delta(|U|-|W|)
\le |F|+(1-2\delta)\alpha+\delta|U|$ by $|W|\le2(|U|-\alpha)$.
Since $1-2\delta>0$, §§1–2 give the common upper bound
$H_0=(1-2\delta)m+\delta n+e_m m$, with
$e_m=52m^{-1/8}+64m^{-1/4}$. The term $|F|$ was included even if some
recorded points are deleted.

For an indicator with either sign, the centered log moment generating
function has value and first derivative zero at zero. Its second derivative
is the variance in the exponentially tilted two-point distribution. This
is $p_\lambda(1-p_\lambda)\le1/4$ because the two values are one unit apart.
Integrating twice bounds it by $\lambda^2/8$ for $\lambda>0$. The indicators
of deletion inside a fixed $U\setminus W$ are independent and number at
most $n\le2m$. Taking a maximum over pairs costs a sum of exponential
moments, whether or not two pairs use the same vertices. With
$P_m=96m^{3/4}\log m$, this gives
$$
  \mathbb E\exp(\lambda(X_C-H_0))\le\exp(P_m+m\lambda^2/4).
$$
Markov at $\lambda=2s$ bounds the probability of $X_C\ge H_0+sm$ by
$\exp(P_m-s^2m)$, proving (1). Jensen gives
$\mathbb EX_C-H_0\le P_m/\lambda+m\lambda/4$. Taking
$\lambda=2\sqrt{P_m/m}$ gives $\sqrt{P_m m}$, proving (2).
These derivations use $m\ge81$ from §1. If the deletion theorem is read
for all positive integer hosts, $1\le m<81$ is immediate as $e_m>2$ and
$X_C\le2m$. This includes $m=1$, where the optimizing $\lambda$ is zero.

For (1), put $B=U\setminus W$. The Lean theorem `bernoulli_card_hoeffding`
applies on the common host $[1,M]$ since $B\subseteq C$ and $|B|\le2m$.
Its lower tail bounds the event $|D\cap B|+sm\le\delta|B|$ by
$\exp(-s^2m)$. This event is exactly $Y\ge\mathbb EY+sm$ for the fixed
pair. Since $\mathbb EY\le H_0$, summing over at most $\exp(P_m)$ pairs
gives the exponent $P_m-s^2m$ in (1).
[Lean proof of both deletion tails](../../../ErdosSwarm/Erdos530Gap/Hoeffding.lean)

Putting $n\le(1+K\sigma)m$ in (2) gives (3). From
$\log m=8\log(m^{1/8})\le8m^{1/8}$ we obtain
$\sqrt{P_m/m}\le\sqrt{768}\,m^{-1/16}$. The other two errors contribute
at most $116m^{-1/16}$ and $\sqrt{768}<28$. Thus the coefficient is at
most $144m^{-1/16}\le\sigma\delta$ at the stated size threshold. This
gives the asserted $(K+1)\sigma\delta$ allowance.

Phal and Gemini's §3 encodes the possible loss of transversal size
in a bounded-rank hypergraph by a transcript of length $\tau$. In the
audited argument the §1 transcripts are fixed before deletion, and the
equal-cover-number witnesses used in (1) belong to the terminal graphs.
[Phal and Gemini, Lemma 3.1](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex#L303-L328)

## 4. The two finite bounds, lines 270–363

**Checked.** Put $d=1-\delta-\delta^2$. Substituting
$K\delta=2/5$, $\sigma=12\delta/17$ and $c=\delta/5$ gives
$1+K\sigma=109/85<2$ and
$g=\delta-\sigma-K\sigma\delta=(1-(12/17)(7/5))\delta=\delta/85$.

| $K$ | $\delta$ | $\sigma$ | $g$ | $1-c$ |
|---:|---:|---:|---:|---:|
| 96 | $1/240$ | $1/340$ | $1/20400$ | $1199/1200$ |
| 3600 | $1/9000$ | $1/12750$ | $1/765000$ | $44999/45000$ |

**Covering and its explicit cost (281–304).** As $1/2<d<1$ and $N$ is an
integer, $M=\lfloor N/d\rfloor$ belongs to $[N,2N]$. Thus
$m=\sqrt M\ge m_0=2^{256}$. In the first row $\sigma\le1/100$ and
$m_0\ge10^{14}\cdot340^2$. In the second $\sigma\le1/1001$ and
$m_0\ge10^5\cdot12750^2$. Also $\sigma m_0\ge1$, so the seed size
$k_0=\lceil(1-\sigma)m\rceil$ satisfies $(1-\sigma)m\le k_0\le m$.
For each such seed the applicable covering supplies a container containing
the entire seed.
[Large-deficit theorem and hypotheses](../upper-large-deficit/NOTES.md)
· [Stability theorem and hypotheses](../upper-stability/NOTES.md)

For the $K=96$ covering, Lean verifies the signed collision inequality in
§1 of the covering proof. Each ordered pair of distinct exceptional points
contributes to at most one signed displacement in the collision count, giving
the term $|B|(|B|-1)$ for the exceptional set $B$.
[Lean proof of the signed collision bound](../../../ErdosSwarm/Erdos530Gap/SignedCount.lean)

The $K=96$ covering also uses a strict numerical inequality for five
windows. The Lean theorem `row_margin` proves that the lower score exceeds
$48+(491/25)/10000$ throughout the left half of the host. Its hypotheses
are $0<\sigma\le1/100$, relative seed size $1-\sigma\le k_0/m\le1$,
and normalized position $0\le z\le1/2$. The seed rounding above verifies
the size hypothesis. [Lean proof of the five-window inequality](../../../ErdosSwarm/Erdos530Gap/WindowCertificate.lean)

For an exceptional point $x$ with $2x\le M+1$, let $F_x$ be the
covering proof's weighted local count and $Q$ its weighted sum over
missing positive differences. The Lean theorem `window_comparison` bounds
the same lower score from above by $(F_x-Q/(48\sigma m))/(\sigma m)$.
Here $z=(x-1/2)/M$ lies in $[0,1/2]$ and the host condition is
$m\ge10^{14}/\sigma^2$. Combining the two inequalities and multiplying
by $\sigma m>0$ gives the strict estimate used in the exceptional-point
count, $F_x-Q/(48\sigma m)>(48+(491/25)/10000)\sigma m$.
[Lean comparison with the discrete count](../../../ErdosSwarm/Erdos530Gap/WindowComparison.lean)

In the 96 covering, the cutoff $10^{-4}\sigma m$ gives at least
$10^{-4}\sigma m/162$ disjoint supports for each nonexceptional point.
Taking the cube of its sampling probability before capping at one gives
$2\log M$ divided by this lower bound, namely $3240000\log M/(\sigma m)$.
In the 3600 covering the lower bound is $h/(1620000m)$ with
$h\ge499\sigma M$. Its sampling probability cubed is at most
$3240000\log M/(499\sigma m)$. Both fingerprints therefore have size
at most $2qm$, where $q^3=3240000\log M/(\sigma m)$. These are explicit
constants from the covering proofs, so the finite-$N$ application has
no unspecified constant from their asymptotic family-size bounds.
[96 fingerprint construction](../upper-large-deficit/NOTES.md#5-from-the-certificate-to-canonical-containers)
· [3600 fingerprint construction](../upper-stability/NOTES.md#fingerprints)
· [Phal and Gemini, Lemma 4.4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex#L762-L847)

For $K=96$, Lean verifies the sampling step with this same $q$. Fix a
$k_0$-point Sidon seed $S$. Assume at most $96\sigma m$ points
$x\in[1,M]\setminus S$ have fewer than $10^{-4}\sigma m$ ordered
representations $x=a+b-c$ from $S$.
Then `exists_fingerprint_of_few_exceptions` gives a fingerprint
$T\subseteq S$ with $|T|\le2qm$. Its extension contains $S$ and has
at most $(1+96\sigma)m$ points.
[Lean proof of the fingerprint bound](../../../ErdosSwarm/Erdos530Gap/Fingerprint.lean)

With $f=\lfloor2qm\rfloor$ there are at most
$\sum_{j=0}^f M^j=(M^{f+1}-1)/(M-1)\le M^{f+1}$ fingerprints.
The logarithm divided by $m$ is at most
$$
 B_m=2(3240000/\sigma)^{1/3}(\log M)^{4/3}m^{-1/3}
       +(\log M)/m .
$$
The containers, all terminal graph pairs and their witnesses $W$ can
therefore be fixed before one samples the global deletion.

**Probability of a large Sidon subset (306–325).** For each container the
first two terms of the threshold in (1) sum to at most
$(1-\delta+K\sigma\delta)m=(1-\sigma-g)m$. If $e_m\le g/2$, choose
$s=g/2$. The threshold in (1) is then at most $(1-\sigma)m\le k_0$.
A surviving Sidon set of size at least $k_0$ has a $k_0$-element Sidon
subset and hence triggers the event in (1) for some original container.
The logarithm of the union bound is at most
$m(B_m+P_m/m-g^2/4)$. The condition $B_m+P_m/m\le g^2/8$ leaves an
exponent at most $-g^2m/8$. This argument allows all events to depend
on the same global deletion.

The endpoint $m_0$ suffices for the whole real range $m\ge m_0$.
Indeed the derivative of $m^{-a}(\log m)^b$ has the sign of
$b-a\log m$ there. For the first and second terms of $B_m$ and for
$P_m/m$ the respective values of $b/a$ are $4,1,4$, using
$\log M=2\log m$. Also $\log m_0=256\log 2>128$, by integrating
$1/x>1/2$ on $[1,2)$. Both powers defining $e_m$ decrease.

The common estimates in the note check directly. The largest
$3240000/\sigma$ is $3240000\cdot12750<2^{36}$,
$(512\log 2)^{4/3}<2^{12}$ and $2^{-256/3}<2^{-85}$.
These bound the first term of $B_{m_0}$ by $2^{-60}$.
Adding the second and the graph term gives
$2^{-60}+512\cdot2^{-256}+96\cdot256\cdot2^{-64}<g^2/8$.
Also $e_{m_0}=52\cdot2^{-32}+64\cdot2^{-64}<g/2$.
Both comparisons hold for the smaller $g=1/765000$, and
$g^2m_0/8>2>\log4$. The probability in question is strictly below $1/4$.

**Independent endpoint calculation.** For a candidate $N_0=2^b$ with $b$
even, put $u=2^{b/2}$. Use the chord of $1/x$ on each of the four equal
subintervals of $[1,2]$. Convexity gives
$$
 \log 2<
 \tfrac14\left(\tfrac12+\tfrac45+\tfrac23+\tfrac47+\tfrac14\right)
 =\tfrac{1171}{1680}<\tfrac7{10}.
$$
Thus $H=(b/2)(1171/1680)$ bounds $\log u$ and $J=2H$ bounds
$\log(u^2)$. Let $v=\lfloor u^{1/4}\rfloor$ and $z=\lfloor u^{1/8}\rfloor$,
obtained by iterated integer square roots. For an entropy budget $T$, put
$$
 R=T-\frac{J}{u}-\frac{96H}{v}.
$$
The script tests $R>0$ and
$8(3240000/\sigma)J^4/u<R^3$. Cubing preserves the inequality because
both sides before cubing are nonnegative. This certifies $B_u+P_u/u<T$.
The error satisfies $e_u\le 52/z+64/v$. Starting at $b=16$ and doubling
$b$, both rows first pass $T=g^2/512$ and $52/z+64/v<g/64$ at $b=512$.
The monotonicity above extends both conclusions to every $m\ge 2^{256}$.
[Independent arithmetic](verify_constants.py)

**Enough survivors and strict rounding (327–342).** The number of
survivors has mean $\mu=(1-\delta)M$ and variance
$M\delta(1-\delta)\le2N\delta$. The strict inequality
$M>N/d-1$ gives
$$
 \mu-N>\frac{\delta^2N}{d}-(1-\delta)>\delta^2N-1
             \ge\delta^2N/2,
$$
since $\delta^2N\ge2$. Chebyshev therefore bounds the probability of fewer
than $N$ survivors by $8/(\delta^3N)<1/4$. Both size conditions hold at
$2^{512}$ for each row and persist as $N$ increases. The two failure
probabilities sum to less than $1/2$, so some outcome has enough survivors
and contains no $k_0$-element Sidon set.

For the $K=96$ row at $N\ge2^{512}$ the Lean proof bounds this same
shortfall by applying the upper Hoeffding tail to the number of deleted
points in the entire host, with $s=\delta^2/2$ and scale $N$.
[Lean proof of the survivor count](../../../ErdosSwarm/Erdos530Gap/Assembly.lean#L699-L729)

Multiplying out the actual threshold comparison gives
$$
 (1-c)^2d-(1-\sigma)^2
 =\frac{\delta}{85}
  -\left(\frac{14}{25}+\frac{144}{289}\right)\delta^2
  +\frac{(9-\delta)\delta^3}{25}.
$$
The quadratic coefficient in parentheses is less than $2$, the cubic
term is positive, and $\delta(1/85-2\delta)>0$ because $\delta\le1/240$.
As a direct check, the exact positive margins in the two rows are
$735254351/23970816000000$ and $61345697408711/47403225000000000000$,
respectively. Since $Md\le N$ and both linear factors are positive,
$(1-\sigma)m<(1-c)\sqrt N$. Trimming to any $N$ survivors preserves the
exclusion. Their largest Sidon subset has integer size at most
$k_0-1<(1-\sigma)m$, including when $(1-\sigma)m$ is already an integer.
The script also evaluates the actual floor $M$ and ceiling $k_0$ by integer
division and square root at $N=2^{362}$ and $2^{512}$ for the respective rows.
[Phal and Gemini, §5.1](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex#L851-L917)

**Smaller threshold for the 96 covering (344–363).** At $u=2^{181}$,
the same integer-root test gives $v=41841505624942$ and $z=6468501$.
It gives $52/z+64/v<g/2$ and passes the cubed comparison with $T=g^2/8$
for $g=1/20400$. The monotonicity test applies since $\log u>181/2>4$.
At $N_*=2^{362}$ the cover hypothesis $u\ge10^{14}\cdot340^2$, the
seed rounding $\sigma u\ge1$, and $g^2u/8>2$ all hold. The script
also checks $\delta^2N_*>2$ and $\delta^3N_*>32$ for $\delta=1/240$.
The probability and trimming arguments therefore apply to every integer
$N\ge N_*$.

The note's own roundings also check. The cubic Taylor sum at $7/10$ is
$12013/6000>2$. Thus $\log(u^2)<362(7/10)<256$. Cubing the positive
sides gives $(3240000\cdot340)^{1/3}<2^{11}$, $256^{4/3}<2^{11}$
and $u^{-1/3}<2^{-60}$. The first term of $B_u$ is therefore below
$2^{-37}$. Since $(19/16)^4<2$, the graph term is bounded by
$96\cdot181\cdot7\cdot16/(10\cdot19\cdot2^{45})$. Adding this to
$2^{-37}+256/u$ gives less than $g^2/8$. The two error terms are at
most $52/2^{22}+64/2^{45}<g/2$. The script checks these rational
comparisons separately. [Independent arithmetic](verify_constants.py)

## 5. The individual transversal question, lines 365–398

**Checked.** Write $\alpha_C$ for the original Sidon maximum. The conflict
hypergraph has $t=n-\alpha_C$, and after deletion its cover number is
$n-|D\cap C|-X_C$. Subtracting and taking expectations gives
$\mathbb E[t-\tau(H_D)]=\mathbb EX_C+\delta n-\alpha_C$.
Substituting (2) gives the stated error plus
$2\delta t+(1-2\delta)(m-\alpha_C)$. For a container supplied by a seed,
the size guarantee gives $m-\alpha_C\le\sigma m$. The displayed
contribution is thus at most $(1-2\delta)\sigma m$. Attainment of the
allowance discussed at lines 379–382 would require an example.

The finite upper bounds in §4 use (1), the covering theorems, and the
survivor count. Equation (3) describes the corresponding expectation.
In particular, the reference to (3) at lines 385–387 should point to (1)
for the explicit union bound. The stronger proposed $O(\delta t)$ drop
for the original hypergraph is a separate question. The earlier integer
obstructions use an exponentially long interval. The original literature check covered Phal–Gemini, Bailleul–Riblet and Park.
Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. The Yang comparison in the
introduction and the historical attribution of the graph lemma could
not be checked against primary sources in that collection.
[Earlier obstruction](../hypergraph-deletion/NOTES.md) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
· [Bailleul and Riblet](https://arxiv.org/abs/2605.03181)

## Reproduction

From the repository root, run

    python3 -B experiments/erdos530/upper-canonical-deletion/verify_constants.py

The standalone script uses the Python standard library. It reports the
two parameter rows, the certified thresholds, and the exact squared margins.
The graph, interval and probability arguments above were checked on paper.

### Lean check of the witness

Run the following from the repository root after `scripts/check.sh`.
At $N\ge2^{512}$, `exists_survivors` supplies a set of at least $N$
points. The host parameters put it in $[1,2N]$ and give the strict
coefficient comparison. The first check trims it to exactly $N$ points
and states the bound for every Sidon subset. The second checks the type
of the public theorem for real sets. The two axiom reports include all
transitive dependencies.
[Survival and trimming](../../../ErdosSwarm/Erdos530Gap/Assembly.lean#L731-L805) · [Eight proved inputs and public theorem](../../../ErdosSwarm/Erdos530Gap/Main.lean) · [Definition of $\ell$](../../../ErdosSwarm/Erdos530Real.lean)

```sh
lake env lean --stdin <<'LEAN'
import ErdosSwarm.Erdos530Gap.Main

/-! Check the finite Erdős #530 bound and its integer witness. -/

open ErdosSwarm.Erdos530Gap

namespace CanonicalDeletionAudit

theorem host_witness (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    ∃ A ⊆ host (2 * N), A.card = N ∧
      ∀ S ⊆ A, IsSidon (S : Set ℕ) →
        (S.card : ℝ) < (1199 / 1200 : ℝ) * Real.sqrt N := by
  obtain ⟨A, hA, hsize, hbad⟩ := exists_survivors inputs N hN
  obtain ⟨_, hM, _, _, _, _, _, hc, _, _⟩ := host_parameters N hN
  exact trim_survivors hA hsize hM hbad hc.le

example (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (1199 / 1200 : ℝ) * Real.sqrt N :=
  visible_gap N hN

#print axioms host_witness
#print axioms ErdosSwarm.Erdos530Gap.visible_gap

end CanonicalDeletionAudit
LEAN
```
