# The deletion constant for Erdős #530

**Theorem 1.** In each row, every integer \(N\) in the stated range has
an \(N\)-point witness \(A\subseteq[1,2N]\) whose largest Sidon subset
has size strictly less than the displayed multiple of \(\sqrt N\).

| Covering deficit \(\sigma\) | Input \(K\) | Range | Multiple of \(\sqrt N\) |
|---:|---:|---:|---:|
| \(1/135\) | \(35.9\) | \(N\ge2^{362}\) | \(421/422\) |
| \(1/135\) | \(35.9\) | \(N\ge2^{512}\) | \(269/270\) |
| \(1/100\) | \(37.5\) | \(N\ge2^{512}\) | \(199/200\) |

The last saving, \(1/200\), exceeds twice the previous \(1/428\).
All three conclusions apply to \(\ell(N)\), the minimum over real
\(N\)-point sets of the largest size of a Sidon subset. Integer witnesses
have the same pair-sum equalities in the reals. We include repeated
summands in the Sidon condition.

These are paper proofs with exact arithmetic certificates. The first
row uses a sharp expectation bound for graphs. For the other two rows
we also show that a terminal graph with an independent set close to
\(\sqrt M\) has few vertices outside it. This uses the positions of the
vertices in \([M]=\{1,\ldots,M\}\). The existing Lean theorem
`ErdosSwarm.Erdos530Gap.visible_gap` proves the saving \(1/1200\) for
\(N\ge2^{512}\). [Certified input rows and the \(427/428\) bound](../upper-smaller-k/NOTES.md) ·
[Lean theorem](../../../ErdosSwarm/Erdos530Gap/Main.lean)

## 1. Exact optimization of the previous estimate

Write \(m=\sqrt M\). Suppose a family of containers of size at most
\((1+K\sigma)m\) covers all Sidon sets of size
\(\lceil(1-\sigma)m\rceil\). Let \(\delta\) be the deletion probability
and \(q=1-\delta\). The previous graph estimate
\((1-2\delta)\alpha+\delta |U|\), with \(\alpha\le(1+o(1))m\), gives
the normalized upper bound \(1-\delta+K\sigma\delta+o(1)\).
Thus the gap available for the finite errors and concentration is
\[
 g=\delta-(1+K\delta)\sigma .
\]
Take \(M=\lfloor N/(1-\delta-\eta)\rfloor\), where \(\eta\ge0\) is the
density reserved for trimming. If the survivor bound and the size
condition hold, the final saving is at least
\[
 s(K,\delta,g,\eta)
 =1-\frac{1-\sigma}{\sqrt{1-\delta-\eta}}
 =1-\frac{1+(K-1)\delta+g}{(1+K\delta)\sqrt{1-\delta-\eta}}.       \tag{1}
\]
Here \(0<\delta<1/2\), \(g<\delta\), \(1-\delta-\eta\ge1/2\), and the
chosen \(\sigma>0\) must have a covering theorem. The earlier choices
\(K\delta=2/5,\ \sigma=12\delta/17,\ \eta=\delta^2\) give
\(g=\delta/85\) and certify \(s\ge2/(25K)\) in their stated rows.
[Canonical deletion, §§3–4](../upper-canonical-deletion/NOTES.md)

**Proposition 2.** For \(K\ge1\), the supremal saving in (1) with
freely varying deficit and vanishing errors is
\[
 s_K=1-\frac{1+(K-1)d_K}{(1+K d_K)\sqrt{1-d_K}},
 \qquad d_K=\frac{2}{2K+1+\sqrt{8K^2+1}} .
\]
The scaled constant satisfies \(\lim_{K\to\infty}K s_K=3/2-\sqrt2\).

*Proof.* The ratio subtracted in (1) increases with \(g\) and \(\eta\).
Take their infimal values zero. Positive fixed \(g\) can approach zero
after taking the host sufficiently large when both the error and the
log family size are \(o(m)\) before normalization. Section 2 attains \(\eta=0\) at finite
\(N\). At \(g=\eta=0\) the logarithmic derivative of the ratio is
\[
 \frac{1}{2(1-\delta)}
 -\frac{1}{(1+(K-1)\delta)(1+K\delta)} .
\]
Its sign is that of \(K(K-1)\delta^2+(2K+1)\delta-1\), strictly
increasing from a negative value to a positive one on \([0,1/2]\).
Its unique zero is \(d_K\). The corresponding
\(\sigma=d_K/(1+K d_K)\) satisfies \(K\sigma<1\).
With \(x=K d_K\to\sqrt2-1\), expansion of (1) gives
\(K s_K=x/(1+x)-x/2+O(1/K)\), yielding the limit. Equivalently, for
\(\sigma=a\delta\) and \(K\delta=x\), the leading scaled saving is
\(x(a-1/2)\) with \(a\le1/(1+x)\). Its maximum is
\(3/2-\sqrt2=0.08578643\ldots\). If one prescribes
\(\eta=\delta^2\), the same calculation at \(g=0\) puts the minimizer
at the unique positive root of
\((1+2\delta)(1+(K-1)\delta)(1+K\delta)=2(1-\delta-\delta^2)\)
within the feasible range, or at the nearest feasible endpoint. The
leading constant is the same. \(\square\)

At \(K=35.9\), \(0.00238672<s_K<0.00238673\). The accepted \(35.9\)
certificate gives width \(b=K/135\) at the particular deficit \(1/135\).
For a fixed certified width \(1+b\), the optimal old deletion probability
at target deficit \(\sigma\) approaches \(\sigma/(1-b)\). The old
saving approaches \(1-(1-\sigma)/\sqrt{1-\sigma/(1-b)}\). This increases
for \(\sigma<1-2b\), by differentiation, so reusing that same cover at
any smaller deficit gives its best value at \(1/135\). The resulting
ceiling lies between \(0.00236114\) and \(0.00236115\). The first row
of Theorem 1 exceeds this ceiling at the original finite threshold.
[Scope of the two covering coefficients, Theorem 1](../upper-smaller-k/NOTES.md)

## 2. A sharp graph estimate and exact host size

**Lemma 3.** In a finite simple graph \(G\) on \(n\) vertices, retain
each vertex independently with probability \(q\), obtaining \(G_q\).
With \(\tau(G)\) the minimum vertex cover size and \(\alpha(G)=n-\tau(G)\),
\[
 \mathbb E\tau(G_q)\ge q^2\tau(G),\qquad
 \mathbb E\alpha(G_q)\le q^2\alpha(G)+q(1-q)n.                    \tag{2}
\]
Both bounds are equalities on every disjoint union of edges and isolates.

*Proof.* In every induced graph \(H\), the vertex-cover witness lemma
gives \(W\) with \(|W|\le2\tau(H)\) and \(\tau(H[W])=\tau(H)\).
Deleting \(v\notin W\) preserves the cover number. Deleting a vertex
in \(W\) lowers it by at most one, by adjoining \(v\) to a surviving
cover. Hence \(\sum_{v\in H}(\tau(H)-\tau(H-v))\le2\tau(H)\).
Let \(T(q)=\mathbb E\tau(G_q)\). The expectation is a polynomial,
affine in each individual vertex probability. Differentiating one
probability gives the expected difference between keeping and deleting
that vertex, with the others sampled as before. Multiplication by \(q\)
and summation give
\[
 qT'(q)=\mathbb E\sum_{v\in G_q}\big(\tau(G_q)-\tau(G_q-v)\big)\le2T(q).
\]
Thus \(T(q)/q^2\) is nonincreasing for \(q>0\). Compare with \(q=1\)
and use \(\mathbb E|V(G_q)|=qn\). The endpoint \(q=0\) is immediate.
Each disjoint edge requires one cover vertex exactly when both endpoints
survive. This proves equality. \(\square\)
[Vertex-cover witness with proof, §3](../upper-canonical-deletion/NOTES.md) ·
[Differentiation under vertex sampling](../upper-sidon-deletion/NOTES.md)

The gain over the old graph mean is exactly \(\delta^2(n-\alpha)\)
in the upper estimate. For every integer \(\alpha\le n\le2\alpha\)
there is a matching with \(n-\alpha\) edges and \(2\alpha-n\) isolates.
Consequently (2) is sharp given just \(n,\alpha\) in this range.
Independent thinning in two rounds has the same final law at the
product retention probability. The new scalar gap at width \(1+K\sigma\)
is \(\delta-(1+Kq\delta)\sigma\). In the range \(K\sigma\le1\), a
positive final saving requires \(\delta<2\sigma-\sigma^2\le2/K\).
Thus the extra \(\delta^2K\sigma\) in the normalized gap is
\(O(K^{-2})\) uniformly there. Doubling the leading constant requires
additional information about the graphs. Section 4 uses their additive
quadruples.

**Lemma 4.** Suppose \(n\le a m\) and let \(X=\alpha(G_q)\). For
\(0<z\le2a\delta\),
\[
 \Pr\{X\ge\mathbb E X+zm\}\le
       \exp\{-z^2m/(4a\delta)\}.                                  \tag{3}
\]
Also, for \(M=\lfloor N/q\rfloor\) and \(0<q<1\), independent
retention in \([M]\) gives exactly \(N\) survivors with probability
at least \(1/(M+1)\).

*Proof.* Reveal the bits one at a time. Conditional on the past, the
increment of the martingale of conditional expectations is
\(h(B-q)\), where \(B\) is the next retention bit. The two conditional
means differ by \(0\le h\le1\), because adding a vertex changes
\(\alpha\) by zero or one. The increment has mean zero, absolute
value at most one and variance at most \(q\delta\le\delta\).
For \(|u|\le1\), \(e^u\le1+u+u^2\) by the power series
(\(\sum_{k\ge2}1/k!=e-2<1\)). For \(0\le t\le1\) the conditional
exponential moment is therefore at most \(\exp(t^2\delta)\).
Iterate, apply Markov's inequality, and take \(t=z/(2a\delta)\).
For the size assertion, the ratio of successive binomial probabilities
at \(j\) and \(j-1\) is \((M-j+1)q/(j(1-q))\). It is at least one
exactly when \(j\le(M+1)q\). Since \(N<(M+1)q\le N+q<N+1\),
\(N\) is a mode. The largest of \(M+1\) probabilities summing to one
is at least \(1/(M+1)\). \(\square\)

## 3. The \(35.9\) row at \(N\ge2^{362}\)

Use \(\sigma=1/135,\ K=35.9,\ b=K\sigma,\ a=1+b\). For
\(m\ge10^{14}\sigma^{-2}\) the covering theorem bounds the log
number of containers, divided by \(m\), by
\[
 B_m=2(3240000/\sigma)^{1/3}(2\log m)^{4/3}m^{-1/3}
       +2(\log m)/m .                                               \tag{4}
\]
For each container \(C\) the graph refinement gives at most
\(\exp(P_m)\) pairs \((F,G)\), \(P_m=96m^{3/4}\log m\). Every
Sidon \(I\subseteq C\) satisfies \(I\subseteq F\cup U\) and
\(I\cap U\) is independent in \(G\) for one such pair, where
\(U=V(G)\subseteq C\setminus F\). We have \(|F|\le64m^{3/4}\),
\(\alpha(G)\le(1+52m^{-1/8})m\).
[Cover and count, Theorem 1 and §4](../upper-smaller-k/NOTES.md) ·
[Graph refinement and interval lemma, §§1–2](../upper-canonical-deletion/NOTES.md)

Set \(\delta=0.010072,\ q=1-\delta,\ M=\lfloor N/q\rfloor\).
Then \(N\le M\le2N\) and \(m\ge2^{181}\). By (2) the mean of
\(Y=|F|+\alpha(G_q)\), divided by \(m\), is at most
\[
 1-\delta+q\delta b+e_m,\qquad e_m=52m^{-1/8}+64m^{-1/4}.
\]
With \(z=0.0000042\), the rational bounds below give
\[
 e_m+z<\delta(1-qb)-\sigma,\qquad
 B_m+P_m/m+\log(M+1)/m<z^2/(4a\delta),\qquad z<2a\delta.          \tag{5}
\]
Indeed the functions \(m^{-u}(\log m)^v\) decrease for
\(\log m>v/u\) when \(u>0,v\ge0\). At \(m_0=2^{181}\) use
\(\log 2<7/10\), \((3/2)^8<2^5\), \((19/16)^4<2\),
\((3240000/\sigma)^{1/3}<2^{11}\) and \(256^{4/3}<2^{11}\).
The first upper error is \(e_m\le104/(3\cdot2^{22})+64/2^{45}\).
The left side of the second comparison is bounded by
\[
 2^{-37}+256/m_0+
 96\cdot181\cdot(7/10)\,16/(19\cdot2^{45})
 +3\cdot181\cdot(7/10)/m_0 .
\]
Here \(M+1\le m^3\). The cubic Taylor sum for \(e^{7/10}\) exceeds
two, and \(\log2\ge1/2\) follows by integrating \(1/x\) on \([1,2]\).

By (3) and a union bound, the probability that some \(Y\) reaches
\((1-\sigma)m\) is less than \(1/(M+1)\). On the exact-size event
from Lemma 4 there is therefore an outcome where every Sidon subset
has fewer than \(\lceil(1-\sigma)m\rceil\) points. Its integer size
is then strictly below \((1-\sigma)m\). Finally
\((1-\sigma)^2<q(421/422)^2\) and \(qM\le N\). This proves the
first row.

## 4. Recovering a size bound from a large independent set

**Theorem 5.** Let \(m=\sqrt M\ge2^{256}\) and \(|C|\le2m\).
There is a family of pairs covering the Sidon subsets of \(C\) as in
§3 with
\[
 \frac{|F|}{m}\le f_m=64m^{-5/32},\qquad
 \log\#\{(F,G)\}\le24m^{27/32}(1+\tfrac5{16}\log m).              \tag{6}
\]
For every resulting \(G\) on \(U\) and every
\(\lambda_0=4\cdot10^{-6}\le\lambda\le1/100\),
\[
 \alpha(G)\ge(1-\lambda)m\quad\Longrightarrow\quad
                       |U|<(1+96\lambda)m .                       \tag{7}
\]
The seed used to deduce (7) can be any independent set of size
\(\lceil(1-\lambda)m\rceil\) in \(G\). It can contain additive
quadruples, whose excess sum and difference representations appear in
(10) and (11).

### Refinement and multiplicities

An additive quadruple is a four-element subset supporting an equal
sum of disjoint pairs. Run the five rules of the canonical refinement
with integer threshold \(L=\lceil m^{5/32}\rceil\). Write \(n_0=|C|\).
We recall the bounds from its proof before the specialization of \(L\).
Rule 1 controls the graph degree and rules 2 and 3 control the pair
and vertex degrees of stored triples. The insertion accounting gives
maximum graph degree below \(2L\), at most \(2n_0L\) edge insertions
and \(6n_0L^2\) triple insertions. These arguments use \(L\ge3\)
and the fact that three distinct integers have at most three completions
to an additive quadruple.
The five positive-answer counts are at most \(1,1,2,2,6\) times
\(n_0/L\). Thus there are at most \(H=24m/L\) positive answers
and \(|F|\le2H\le64m^{27/32}\). Each query either removes a vertex
or inserts a new graph edge. The insertion count bounds the number
of queries by \(n_0+2n_0L\le J=6mL\). The set of positive query
indices determines the branch, including its stopping time. With
\(p=H/J=4/L^2<1\), the number of possible index sets is at most
\[
 \sum_{j\le H}\binom{\lfloor J\rfloor}{j}
 \le p^{-H}(1+p)^{\lfloor J\rfloor}
 \le \exp\{H(1+\log(J/H))\}.
\]
Since \(L\le2m^{5/32}\), this proves (6).
[Five rules, insertion bounds and replay, §1](../upper-canonical-deletion/NOTES.md)

At most \(16m^{47/32}\) additive quadruples on **all of \(U\)**
contain no graph edge. Indeed, each such quadruple is active or
contains a stored triple. At termination there are at most
\(n_0L^3/4\) active quadruples and \(2n_0L^2/3\) stored triples.
Each triple has at most three completions. This bounds the count by
\(n_0(L^3/4+2L^2)\le n_0L^3\le16m^{47/32}\).
Since \(47/32<7/4\), every independent set still meets the quadruple
hypothesis in the proof of the interval lemma in §3, and
\(\alpha(G)\le(1+52m^{-1/8})m\). Write \(D=2L\le4m^{5/32}\)
for the degree bound.

Fix an independent \(S\) of size \(k=\lceil(1-\lambda)m\rceil\le m\).
For \(A\subseteq U\), let \(e(A)\) count its additive quadruples and
let \(r_A(d)\) count its ordered representations of the positive
difference \(d\). Write \(r_A^+(y)\) for its **ordered** two-term sum
count, including diagonal pairs. We use the elementary comparison
\[
 \sum_{d>0}\binom{r_A(d)}2\le |A|+3e(A).                          \tag{8}
\]
Each disjoint equal-difference comparison counts one of the two
comparisons per quadruple. Overlapping pairs give three-term
progressions. If a midpoint in \(A\) supports \(j\) progressions,
their outer pairs produce \(\binom j2\) quadruples, and the common
sum identifies the midpoint. Summing \(j\le1+\binom j2\) proves (8).
[Interval lemma, §2](../upper-canonical-deletion/NOTES.md)

Independence gives \(e(S)\le16m^{47/32}\), so (8) gives
\(\sum\binom{r_S(d)}2\le50m^{47/32}\). Each graph edge belongs to at most
\(3|U|\) additive quadruples, by choosing a third vertex and one of
its three completions. There are at most \(|U|D/2\) graph edges.
Consequently
\[
 \begin{aligned}
 e(U)&\le16m^{47/32}+3|U|^2D/2\le40m^{69/32},\\
 \sum_{d>0}r_U(d)^2&\le246m^{69/32},\qquad
 \sum_y r_U^+(y)^2=|U|^2+2\sum_{d>0}r_U(d)^2\le496m^{69/32}.
 \end{aligned}                                                      \tag{9}
\]
For the second inequality use \(r^2=r+2\binom r2\), sum
\(\sum_{d>0}r_U(d)=\binom{|U|}2\), and apply (8). The energy identity
counts the same ordered equalities as \(a+b=c+d\) and \(a-c=d-b\).

Let \(R_S(x)=|\{(a,b,c)\in S^3:a+b-c=x\}|\). We need the aggregate
bound
\[
                 \sum_{x\in U\setminus S}R_S(x)\le568m^{29/16}.    \tag{10}
\]
If \(a=b\), the sum \(x+c=2a\) contributes at most
\(\sum_{a\in U} r_U^+(2a)\le\sqrt{|U|\sum_y r_U^+(y)^2}
<32m^{101/64}\), by (9). Otherwise all four entries are distinct
since \(x\notin S\). Quadruples containing no graph edge contribute
at most \(24\cdot16m^{47/32}\) ordered assignments. Every remaining
assignment has an edge from \(x\) to one of \(a,b,c\).

There are \(P\le |U|D\le8m^{37/32}\) edges \(xy\) from \(U\setminus S\)
to \(S\). Let \(A_d\) count these by \(|x-y|=d\) and \(B_j\) by
\(x+y=j\). Each \(A_d\le2m\), since a fixed \(y\in S\) has at most
two partners at distance \(d\). Each \(B_j\le m\) by fixing \(y\).
Both counts sum to \(P\), giving
\(\sum A_d^2\le16m^{69/32}\) and \(\sum B_j^2\le8m^{69/32}\).
When \(y=a\) or \(b\), the two other seed entries realize a prescribed
nonzero signed difference. By (8),
\(\sum(r_S(d)-1)_+^2\le100m^{47/32}\). Thus those two roles cost
at most \(2\sum A_dr_S(d)\le2P+80m^{29/16}\) by Cauchy–Schwarz.

When \(y=c\), the other two seed entries sum to \(x+y\).
If \(h_j\) counts unordered off-diagonal pairs of sum \(j\), then
\(\sum_j\binom{h_j}2=e(S)\), since distinct pairs of a fixed sum
are disjoint and a four-set has at most one equal-sum partition.
We have \(r_S^+(j)\le3+2(h_j-1)_+\) and
\(\sum_j(h_j-1)_+^2\le32m^{47/32}\).
This role costs at most \(\sum B_j r_S^+(j)\le3P+32m^{29/16}\).
Adding the diagonal, edge-free and edge contributions gives (10),
as \(32+384+40+80+32=568\).

### A signed count for a seed with repeated differences

Use the **uniform** \(R=100,\ s=48\) row of the signed-window
certificate with allowance \(r=1/100\). Its two nonnegative, decreasing
tent sums are \(w_+,w_-\), evaluated at distance divided by \(\lambda M\).
Write \(W=w_++w_-\), \(C_0=W(0)\le120\),
\(g(w)=\min_{j\ge1,\ j\in\mathbb Z}(j-1+w/j)\),
\(g_*=\max_\pm g(w_\pm(0))\).
The row gives \(19<g_*\le20\). At \(x\in U\setminus S\) in the
left half \((x-1/2)/M\le1/2\), put
\[
 F_x=\sum_{a\in S}g\!\left(w_{\operatorname{sign}(a-x)}
                   (|a-x|/(\lambda M))\right),\quad
 Q_0=\sum_{d>0}W(d/(\lambda M))(1-r_S(d)).
\]
The signed quantity \(Q_0\) counts actual differences with multiplicity.
[Uniform certificate, §§1–4](../upper-large-deficit/NOTES.md) ·
[Exact coefficients and rectangle checks](../upper-large-deficit/check.py)

For every subset \(B\) of these left-half points and \(b=|B|\),
\[
            \sum_{x\in B}F_x\le b(b-1)+Q_0+18000m^{29/16}.         \tag{11}
\]
To prove it, use signed displacements \(d=a-x\ne0\). When
\(r_S(|d|)>0\), choose \(u,v\in S\) with \(u-v=d\). The ordered
triple \((a,v,u)\) represents \(x\), and distinct displacements at
\(x\) have distinct first entries. Charge these scores at most
\(g_*\sum_{x\in B}R_S(x)\). For the other displacements write
\(f(d)=|\{x\in B:x+d\in S\}|\). The inequality
\(g(w)f\le f(f-1)+w\) for integer \(f\ge0\) follows by choosing
\(j=f\) when \(f>0\). Its weight cost over both signs is at most
\[
 Q_0+C_0\sum_{d>0}(r_S(d)-1)_+\le Q_0+50C_0m^{47/32}.
\]
For an ordered \(x\ne x'\), the number of common signed displacements
is at most \(r_S(|x-x'|)\). The excess in the collision count above
\(b(b-1)\) is therefore at most
\[
 2\sum_{d>0}r_U(d)(r_S(d)-1)_+\le320m^{29/16}.
\]
This is Cauchy–Schwarz with (9) and
\(\sum(r_S-1)_+^2\le2\sum\binom{r_S}2\le100m^{47/32}\).
Now (10) and \(568\cdot20+50\cdot120+320<18000\) prove (11).

### Passing the uniform window certificate to \(Q_0\)

Put \(b_0=s\lambda m\). For every \(x\in U\setminus S\) in the left
half, the analytic estimate from the uniform row gives
\[
                    F_x-Q_0/b_0>(s+r g_*)\lambda m.                \tag{12}
\]
We give the transfer details because the seed need only be independent
in \(G\). Put \(y_a=(a-1/2)/M\), \(\mu=m^{-1}\sum_{a\in S}\delta_{y_a}\)
and \(\kappa=k/m\in[1-\lambda,1]\). The certificate uses
\(u_h(t)=\mu([t,t+h])/h\). For any \(h>0\) the window identity is
\[
 \int u_h^2=\frac{k}{Mh}+
       \frac{2}{Mh}\sum_{d>0}r_S(d)(1-d/(Mh))_+ .
\]
Subtract the weighted multiplicities from the full positive grid
sum, which is at most \(Mh/2\) by right rectangles. This gives
\[
 \frac1M\sum_{d>0}(1-r_S(d))(1-d/(Mh))_+
       \le\frac{k}{2M}+\frac h2(1-\textstyle\int u_h^2).
\]
This is exactly inequality (2) of the uniform proof with signed
multiplicities. Summing the ramp estimates there over the tents gives
its (3) with \(Q_0\). Subtracting from the local score \(F_x\) then
gives its (4) with \(Q_0\). The diagonal correction is still bounded
by \(C_0/(2s\cdot10^{14})\), since \(m\lambda^2\ge10^{14}\).
[Ramp estimates, equations (2)–(4)](../upper-large-deficit/NOTES.md)

The other use of difference uniqueness in that analytic estimate is
the upper bound for a smoothed density. Take \(h=10^{-10}\lambda\),
replace each \(y\) by \((y+v)/(1+h)\) with \(v\) uniform on \([0,h]\),
and call the resulting density \(f\). Its squared norm is
\((1+h)\int u_h^2\). The window identity and
\(\sum(r_S-1)_+\le50m^{47/32}\) give
\[
 \int f^2\le(1+h)\left(1+\frac{m^{-1}+100m^{-17/32}}{h}\right)
          \le1+10^{-3}\lambda.
\]
Indeed \(m^{-1}+100m^{-17/32}\le10^{-4}\,10^{-10}\lambda_0^2\)
at \(m=2^{256}\) and decreases thereafter. Also
\((1+10^{-10}\lambda)(1+10^{-4}\lambda)<1+10^{-3}\lambda\).
Thus \(\int(f-\kappa)^2\le(2-\lambda+10^{-3})\lambda\).
The smoothing moves points by at most \(h\).

For the remaining analytic inequality, let \(Z_x(y)\) be the score
\(g(w_{\operatorname{sign}(y-y_x)}(|y-y_x|/\lambda))\) for
\(y\ne y_x\), with value zero at \(y_x\). Thus \(F_x=m\int Z_x\,d\mu\).
In the row's notation write \(d_i=c_i(1+\beta_i)\) for the combined
height of its tent of width \(\ell_i\) and \(a_i\) for its ramp factor.
The boundary profile and the two costs are
\[
 \begin{aligned}
 p(u)&=\sum_i d_i a_i(\ell_i-u)_+^2/(2\ell_i),&
 P(y)&=p(y/\lambda)+p((1-y)/\lambda),\\
 C_1&=\sum_i d_i\ell_i,&
 C_2&=\sum_i d_i\ell_i^2(1/6+(1-a_i)^2/3).
 \end{aligned}
\]
By the variation estimate in the uniform proof,
\(\Phi_x=Z_x-\kappa P/s\) has a variation measure of mass at most
\(V_*=4g_*+2p(0)/s\). The \(f\)-mass in radius \(h\) around any point
is at most \(2h+\sqrt{2h}\|f-\kappa\|_2
\le(2\cdot10^{-10}+3\cdot10^{-5})\lambda\). This bounds the smoothing
loss in the normalized score, including the diagonal correction, by
\(E_0=V_*(2\cdot10^{-10}+3\cdot10^{-5})+C_0/(2s\cdot10^{14})\).
Put \(I=\lambda^{-1}\int_0^1 Z_x\),
\(V=\lambda^{-1}\int_0^1(\Phi_x-\int_0^1\Phi_x)^2\) and
\(A=\kappa I-[(1-\kappa^2)C_1/(2\lambda)+\kappa^2 C_2]/s\).
Cauchy–Schwarz applied to \(f-\kappa\) and the centered \(\Phi_x\)
now gives
\[
 \frac{F_x-Q_0/b_0}{\lambda m}
       \ge A-E_0-\sqrt{(2-\lambda+10^{-3})V}.
\]
The rectangle certificate gives \(A-E_0-s-rg_*>0\) and its square
exceeds \((2-\lambda+10^{-3})V\) for \(1/\lambda\ge100\).
We rerun all 3,201 uniform cases with \(r=1/100\) in the certificate.
The least certified squared margin is at least \(51034/1000\), at
the endpoint cell. This proves (12) for every indicated \(x\),
irrespective of its triple count.
[Uniform variance and rectangle bounds, equations (4)–(7)](../upper-large-deficit/NOTES.md)

If at least \(b_0\) points of \(U\setminus S\) lie in the left half,
include each independently in \(B\) with probability \(b_0\) divided
by their number. Then \(\mathbb E b=b_0\) and
\(\mathbb E[b(b-1)]\le b_0^2\). By (12), the expected left side of
(11) exceeds \(b_0^2+Q_0+sr g_*\lambda^2m^2\). But
\[
 18000m^{-3/16}\le18000/2^{48}
   <48\cdot(1/100)\cdot19\lambda_0^2\le sr g_*\lambda^2 .
\]
This contradicts (11). Reflection \(a\mapsto M+1-a\), carrying the
graph along, gives the same bound for the right half. Hence
\(|U|<k+2s\lambda m\le(1+96\lambda)m\), which proves Theorem 5.

## 5. Deleting from the refined graphs

For \(N\ge2^{512}\) use either row below. All decimals are exact.

| \(\sigma\) | \(K\) | \(\delta-\sigma\) | Tail parameter \(z\) |
|---:|---:|---:|---:|
| \(1/135\) | \(35.9\) | \(0.0000135\) | \(0.000009\) |
| \(1/100\) | \(37.5\) | \(0.000020\) | \(0.000011\) |

Put \(q=1-\delta,\ M=\lfloor N/q\rfloor\). Then \(N\le M\le2N\) and
\(m\ge2^{256}\).
Cover at the **target** deficit \(\sigma\) by (4), and use Theorem 5
inside each container. For each final pair, let \(b=K\sigma\),
\(\alpha=\alpha(G)\) and \(Y=|F|+\alpha(G_q)\). By (2),
\[
 \mathbb E Y/m\le f_m+(1-2\delta)\alpha/m+\delta |U|/m,
\]
since replacing the right side of (2) by the older graph estimate
adds \(\delta^2(|U|-\alpha)\ge0\).

If \(\alpha<(1-\sigma)m\), the input width gives
\[
 \mathbb E Y/m\le1-\sigma-\delta(1-2\sigma-b)+f_m.
\]
If \(\alpha\ge(1-\sigma)m\), take
\(\lambda=\max(\lambda_0,1-\alpha/m)\in[\lambda_0,\sigma]\).
Then (7) controls \(|U|\), and the interval lemma gives
\(\alpha/m\le1-\lambda+\lambda_0+52m^{-1/8}\), including the case
\(\alpha>m\). We obtain
\[
 \mathbb E Y/m\le
  1-\delta-(1-98\delta)\lambda+\lambda_0+52m^{-1/8}+f_m .
\]
In both rows \(98\delta<1\). Both mean bounds are strictly below
\(1-\sigma-z\), since \(52m^{-1/8}+f_m<10^{-7}\),
\(\lambda_0+10^{-7}+z<\delta-\sigma\), and
\(\delta(1-2\sigma-b)>z+f_m\).

Apply (3) with \(a=2\), since the inputs have \(1+b<2\).
Here \(z/(4\delta)<1\), so the probability for each pair is at most
\(\exp(-z^2m/(8\delta))\). At \(m_0=2^{256}\), use
\(2\log m_0<360,\ (3240000/\sigma)^{1/3}<2^{11}\), and
\(360^{4/3}<512^{4/3}=2^{12}\). As in §3, all the normalized terms decrease
on this range. Equations (4) and (6) give
\[
 \begin{aligned}
 B_m+24m^{-5/32}(1+\tfrac5{16}\log m)+\log(M+1)/m
 &\le 2^{-61}+360/m_0+24\cdot57/2^{40}+540/m_0
 <z^2/(8\delta) .
 \end{aligned}
\]
Thus the union of all bad events has probability below \(1/(M+1)\).
Use Lemma 4 and the integer threshold argument in §3. The exact final
comparisons are
\[
 (134/135)^2<(1-1/135-0.0000135)(269/270)^2,\qquad
 (99/100)^2<(1-1/100-0.000020)(199/200)^2 .
\]
This proves the two remaining rows of Theorem 1. The doubled saving
uses the one-percent outer cover. With the \(35.9\) outer cover, the
available target deficit is \(1/135\), giving the separate \(269/270\)
row. The one-percent proof also works with the older \(K=96\) outer
cover, since \(1+b=1.96<2\) and \(1-2\sigma-b=0.02\) still gives the
required mean gap.

**Corollary 6.** For either certified target deficit \(\sigma\),
\(\displaystyle\limsup_{N\to\infty}\ell(N)/\sqrt N\le\sqrt{1-\sigma}\).

*Proof.* The proof of (7) allows any fixed \(0<\lambda_0<\sigma\)
once \(m\) is sufficiently large. Its size requirements are
\(m\lambda_0^2\ge10^{14}\),
\(m^{-1}+100m^{-17/32}\le10^{-14}\lambda_0^2\) and
\(18000m^{-3/16}<sr g_*\lambda_0^2\). The normalized count in (6)
tends to zero. Fix \(\sigma<\delta<1/98\) and take
\(\lambda_0<(\delta-\sigma)/4\). The two mean bounds in this section
then leave a fixed positive gap because \(1-2\sigma-b>0\). Choose
\(z>0\) smaller than half this gap and \(4\delta\). The same union and
exact-size bounds hold for all sufficiently large \(N\). Thus the
limsup is at most \((1-\sigma)/\sqrt{1-\delta}\). Let
\(\delta\downarrow\sigma\). \(\square\)

## Reproduction and sources

From the repository root, run the following commands. The first checks
the new constants with integers and rational intervals, enumerates all
five-vertex graphs for Lemma 3, and tests the signed count on the
6,561 disjoint seed and test-set pairs in \([8]\). It computes the 768
signed window integrals for those seeds at three widths and replays
the uniform window certificate used in (12) with allowance \(1/100\).
The second command replays the two input covers.

~~~sh
python3 -B experiments/erdos530/upper-deletion-constant/check.py
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-smaller-k/check.py
~~~

Phal and Gemini's upper-bound proof supplies the interval,
fingerprint and random-host framework. Bailleul and Riblet prove
the lower coefficient \(1/(3\sqrt3)\).
The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. Both proofs average occupied labels of a cyclic Sidon set.
Broader literature and priority remain unchecked.
[Phal and Gemini, §§3–6](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Bailleul and Riblet, Theorem 2.1](https://arxiv.org/abs/2605.03181) ·
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
