# A visible gap for the guaranteed Sidon subset in Erdős #530

**Theorem.** For every integer \(N\ge 2^{512}\) there is an \(N\)-element
set \(A\subseteq\{1,\ldots,2N\}\) such that every Sidon subset of \(A\)
has size strictly less than \((1199/1200)\sqrt N\). Using just the
independently verified container coefficient \(3600\) gives
\((44999/45000)\sqrt N\) at the same threshold.

These are paper proofs with exact arithmetic checks. The first bound uses
the independently verified \(K=96\) covering theorem for deficits at most
one percent. The estimates in §4 give this bound already for \(N\ge2^{362}\).
The second bound uses the verified \(K=3600\) covering theorem. Both
use the deletion argument below. A Sidon set has distinct sums for
distinct unordered pairs, including pairs with a repeated summand.
An integer example is also a real example, so these upper bounds apply
to the guaranteed size \(\ell(N)\).
[Large-deficit covering, §§1–5](../upper-large-deficit/NOTES.md) ·
[Independent verification of the 96 covering](../upper-large-deficit/VERIFY.md) ·
[Independent verification of the 3600 covering](../upper-stability/VERIFY.md)

Phal and Gemini cover the large Sidon subsets of an interval by one-step
extensions \(C_1(T)=\{x:T\cup\{x\}\text{ is Sidon}\}\). Their deletion
transcript gives a saving \(2^{-1050004}\). Here we refine each small
container into graphs by querying vertices and pairs of high degree in
the current constraints. We defer three-term progressions to the
difference count in §2. Yang uses deferred constraints to count the
Sidon subsets of an interval, deferring quadruples with a frequently
represented sum or difference. [Yang, Theorem 1.3 and §4](https://arxiv.org/abs/2611.39808)

A Sidon set follows one sequence of choices in
the refinement. In each resulting graph, *every* independent set has
few additive quadruples, so an interval difference count bounds its
size. A graph has a small induced subgraph with the same minimum
vertex cover size. This gives a quadratic error in the expected
surviving Sidon maximum at the interval scale. Section 5 specifies
the remaining question about the drop relative to the actual
transversal number of a single container.
[Phal and Gemini, §§3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Earlier expectation estimate and modular case](../upper-sidon-deletion/NOTES.md)

## 1. Refining a container into graphs

**Graph refinement lemma.** Let \(M\) be a positive integer,
\(m=\sqrt M\ge 81\), and \(C\subseteq[1,M]\) have \(n\le 2m\) points.
There is a family of pairs \((F,G)\), where \(F\subseteq C\) and
\(G\) is a simple graph on \(U\subseteq C\setminus F\), with the
following properties.

1. For every Sidon \(I\subseteq C\) some pair satisfies
   \(I\subseteq F\cup U\) and \(I\cap U\) is independent in \(G\).
2. \(|F|\le 64m^{3/4}\) and the logarithm of the family size is at
   most \(96m^{3/4}\log m\). All logarithms are natural.
3. Each independent set of \(G\) contains at most \(16m^{7/4}\)
   four-element sets supporting an equal sum of two disjoint pairs.

*Proof.* Fix the order of all queries in each of the five rules below,
for example lexicographic order. A quadruple is a four-element subset
of \(C\) supporting such an equal sum. A fixed triple \(a,b,c\)
belongs to at most three quadruples, since the fourth value is one
of \(a+b-c,a+c-b,b+c-a\). In particular, the complementary pairs
of quadruples through a fixed pair form a simple graph of maximum
degree three.

Start with \(U=C\), empty \(F\), an empty graph \(G\), and an empty
family \(\mathcal L\) of forbidden triples. All constraints live on
\(U\). Keep only triples containing no edge of \(G\). Call an original
quadruple on \(U\) *active* if it contains neither a graph edge nor
a triple in \(\mathcal L\). We follow a fixed Sidon set \(I\). In a
query for a vertex or a pair \(P\), the answer is yes exactly when
\(P\subseteq I\). A vertex or pair recorded on a yes answer is added
to \(F\) and removed from \(U\). Remove all constraints incident to
removed vertices, and drop triples containing a newly inserted graph
edge. Take links from the pre-query state when forming new constraints.

Let \(L=\lceil m^{1/4}\rceil\). Always apply the first eligible rule.

| Rule | Query | No | Yes |
|---|---|---|---|
| 1 | A vertex \(v\) of graph degree at least \(L\) | Remove \(v\) | Record \(v\) and remove all its graph neighbors |
| 2 | A pair \(P\) in at least \(L\) forbidden triples | Add \(P\) to \(G\) | Record \(P\) and remove the third vertex of every such triple |
| 3 | A vertex \(v\) in at least \(L^2\) forbidden triples | Remove \(v\) | Record \(v\) and add their complementary pairs to \(G\) |
| 4 | A pair \(P\) in at least \(L^2\) active quadruples | Add \(P\) to \(G\) | Record \(P\) and add their complementary pairs to \(G\) |
| 5 | A vertex \(v\) in at least \(L^3\) active quadruples | Remove \(v\) | Record \(v\) and add their complementary triples to \(\mathcal L\) |

The invariant is that \(I\cap U\) contains no forbidden set of size
two or three, and \(I\setminus U\subseteq F\). It holds initially.
On a no answer the queried vertex is outside \(I\), or the pair can
be forbidden. On a yes answer the other vertices of an edge, triple
or quadruple containing the recorded set cannot all belong to \(I\).
This proves the invariant, including the additional removals in rules
1 and 2. Every step removes a vertex or inserts a new graph edge.
A graph edge disappears only when an endpoint is removed. Thus at
most \(n+\binom n2\) steps occur.

Here are the bounds on the total insertions, including constraints
later discarded. The maximum degree of \(G\) stays strictly below \(2L\).
Before any insertion its degrees are below \(L\), by rule 1. A batch
from rule 3 adds fewer than \(L\) edges at each vertex, by rule 2
applied to the queried vertex and that vertex. A batch from rule 4
adds at most three at each vertex by the triple completion count.
The other insertions add a single edge. A graph edge can be charged
to its first removed endpoint or counted in the final graph, so the
total number of graph edges inserted is at most \(2nL\).

At every stage a vertex belongs to at most \(2L^2\) stored triples
and a pair to at most \(2L\). Only rule 5 inserts triples. Before it,
the corresponding degrees are below \(L^2,L\) by rules 3 and 2.
The new batch adds fewer than \(L^2\) triples at a vertex by rule 4,
and at most three at a pair by triple completion. Here \(L\ge3\).
Triples which disappear on a vertex removal, together with those at
termination, total at most \(2nL^2\), by charging at the time of
removal or counting degrees in the final set of vertices. Each graph
edge inserted can discard at most \(2L\) more triples. Consequently
at most \(6nL^2\) triples are inserted over the entire run. Every batch
in rules 3–5 consists of distinct, previously absent constraints. For
rule 3 this uses the exclusion of graph edges from stored triples,
and for rules 4 and 5 it uses activity of the queried quadruples.

The yes counts in rules 1 through 5 are bounded, respectively, by
\(n/L,n/L,2n/L,2n/L,6n/L\). In the first two rules at least \(L\)
vertices are removed on each yes. For the other three rules divide
the respective insertion bound by the minimum batch size. There are
at most \(16n/L\) yes steps and at most \(32n/L\) recorded vertices.
Their step numbers suffice to replay the whole run, since the queries
are deterministic. A list of yes step numbers padded with zeros has
at most \((1+5m^2)^{\lfloor16n/L\rfloor}\) possibilities. Use
\(1+5m^2\le m^3\), \(L\ge m^{1/4}\), and \(n\le2m\) for property 2.
The family takes all terminal pairs obtained in this way.

At termination fewer than \(nL^3/4\) quadruples are active if \(U\)
is nonempty, by summing the degrees in rule 5. The weak bound also
holds for empty \(U\). Any other quadruple in a graph independent set
contains a stored triple, and each such triple has at most three
completions. There are at most \(2nL^2/3\) stored triples by the
vertex degree bound. Thus the number of quadruples in that set is at
most \(n(L^3/4+2L^2)\le nL^3\le16m^{7/4}\), since
\(3\le L\le2m^{1/4}\). This proves property 3. \(\square\)

## 2. Independent sets in the terminal graphs

**Interval lemma.** Every independent set \(J\) of a terminal graph
has at most \((1+52m^{-1/8})m\) points.

*Proof.* Put \(j=|J|\) and let \(e\) be its number of quadruples.
For \(d>0\) let \(r_d\) count pairs \(a>b\) of points of \(J\)
with \(a-b=d\). Two distinct representations of \(d\) either overlap
in a three-term arithmetic progression or have four distinct
endpoints. A quadruple \(a<b<c<f\) with \(a+f=b+c\) gives two
disjoint equal-difference comparisons, namely \(b-a=f-c\) and
\(c-a=f-b\). Those are its only ones. If \(t\) progressions have
a given midpoint, their distinct pairs of outer endpoints have the
same sum. Each two of those pairs produce a quadruple, whose common
sum determines that midpoint. Summing \(t\le1+\binom t2\) over the
midpoints in \(J\) bounds the total progressions by \(j+e\). Hence
\[
 \sum_{d>0}(r_d-1)_+\le\sum_{d>0}\binom{r_d}{2}\le j+3e
 \le50m^{7/4}.
\]

For a real width \(w=m^{15/8}\), integrate the sum of the indicators of
\([a,a+w]\), \(a\in J\), over its enclosing interval of length at most
\(M+w\). Its integral is \(wj\) and the integral of its square
is \(wj+2w\sum_{d>0}(1-d/w)_+r_d\), by the
length of each overlap. Cauchy–Schwarz and a decreasing right-endpoint
sum, \(\sum_{d\ge1}(1-d/w)_+\le w/2\), give
\[
 \frac{j^2}{M+w}\le\frac{j}{w}+
          \frac{2}{w}\sum_{d>0}(1-d/w)_+r_d
 \le 1+102m^{-1/8}.
\]
Here \(j\le2m\) and the excess multiplicities contribute at most
\(100m^{7/4}/w\). Since \(w/M=m^{-1/8}\), the arithmetic-geometric
mean inequality applied to \(1+m^{-1/8}\) and \(1+102m^{-1/8}\)
gives the stated bound. This is the sliding-window proof of the
Erdős–Turán estimate with an explicit allowance for repeated
differences. The midpoint count at \(e=0\) also appears in the
verified weak-Sidon argument.
[Phal and Gemini, Lemma 3.2](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Weak-Sidon repeated differences](../upper-weak/VERIFY.md)
\(\square\)

## 3. Random deletion

**Graph lemma.** A finite simple graph on \(U\) with minimum vertex
cover size \(t\) has \(W\subseteq U\) with \(|W|\le2t\) and induced
cover number \(t\).

This is the Erdős–Gallai vertex-cover witness theorem (apply their
Theorem 3.5 with \(p=t-1\) when \(t>0\)). The proof uses the exchange
along a crown. A related \(2k\) kernel follows from Nemhauser–Trotter.
[Erdős–Gallai](https://real.mtak.hu/201132/) ·
[Abu-Khzam, Fellows, Langston and Suters](https://doi.org/10.1007/s00224-007-1328-0) ·
[Nemhauser–Trotter](https://doi.org/10.1007/BF01580444)

*Proof.* When \(|U|>2t\), a maximum independent set \(J\) is larger
than its complement. Choose an inclusion-minimal \(A\subseteq J\)
whose external neighborhood \(B\) satisfies \(|B|<|A|\). Such a set
exists by taking \(J\) first. For any \(a\in A\), Hall's theorem gives
a matching of all \(A\setminus\{a\}\) into \(B\), because every
subset of \(A\setminus\{a\}\) satisfies Hall's condition by minimality.
Thus \(|B|=|A|-1\). Any cover after removing \(a\) spends at least
\(|B|\) vertices on \((A\setminus\{a\})\cup B\), by the matching.
Replacing these cover vertices by \(B\) covers the original graph
as all neighbors of \(A\) belong to \(B\). Removing \(a\) therefore
preserves the cover number. Repetition proves the claim. \(\square\)

Let \(D\) delete each integer independently with probability
\(0<\delta<1/2\). Write \(X_C=\alpha_{\rm Sidon}(C\setminus D)\).
For a terminal pair write \(\alpha=\alpha(G)=|U|-t\). Any surviving
cover of \(G[U\setminus D]\), restricted to \(W\) and augmented by
\(D\cap W\), covers \(G[W]\). Thus, pointwise, the maximum surviving
independent set of \(G\) has size at most
\(\alpha-|D\cap(U\setminus W)|\). By §1, \(X_C\) is bounded by the
maximum over terminal pairs of
\[
 Y=|F|+\alpha-|D\cap(U\setminus W)|.
\]
For an individual pair,
\[
 \mathbb E Y\le |F|+(1-2\delta)\alpha+\delta|U|.
\]

**Deletion theorem.** For any \(C\subseteq[1,M]\) of size
\(n\le2m\), set \(e_m=52m^{-1/8}+64m^{-1/4}\) and
\(P_m=96m^{3/4}\log m\). For every \(s>0\),
\[
 \Pr\{X_C\ge(1-2\delta)m+\delta n+(e_m+s)m\}
 \le \exp(P_m-s^2m).
 \tag{1}
\]
Also
\[
 \mathbb E X_C\le (1-2\delta)m+\delta n+
        (e_m+\sqrt{P_m/m})m.                                  \tag{2}
\]

*Proof.* The preceding estimate and §§1–2 give
\(\mathbb E Y\le (1-2\delta)m+\delta n+e_m m\).
Hoeffding's lemma gives the following estimate. For a sum of
independent Bernoulli variables with either sign,
the centered log moment generating function is at most \(n\lambda^2/8\)
when the sum has at most \(n\) terms. Indeed each summand's centered
log moment generating function and its derivative vanish at zero.
Its second derivative is the variance under exponential tilting of
a two-point variable whose values differ by one, hence at most \(1/4\).
Integrate twice and use independence. Summing the exponential moments
over at most \(\exp(P_m)\) pairs bounds the moment of their maximum.
Use \(n\le2m\), Markov's inequality and \(\lambda=2s\) for (1).
Jensen's inequality bounds the expected maximum above its largest
mean by \(P_m/\lambda+m\lambda/4\). Taking
\(\lambda=2\sqrt{P_m/m}\) gives (2). \(\square\)
[Hoeffding, §4](https://doi.org/10.1080/01621459.1963.10500830)

For \(K,\sigma>0\) and \(n\le (1+K\sigma)m\le2m\), (2) reads
\[
 \mathbb E X_C\le (1-\delta+K\sigma\delta)m+
             (e_m+\sqrt{P_m/m})m .
 \tag{3}
\]
In particular, since \(\log m\le8m^{1/8}\), the finite-size error
coefficient in (3) is at most \(144m^{-1/16}\). For
\(m\ge (144/(\sigma\delta))^{16}\) this gives
\[
               \mathbb E X_C\le (1-\delta+(K+1)\sigma\delta)m .
\]
Taking \(\sigma\) proportional to \(\delta\) yields a quadratic error
uniformly over the canonical containers. The explicit rows below
use the sharper tail bound (1).

## 4. Explicit constants for Erdős #530

Use either row of the table. Here \(\sigma\) is the deficit of the
Sidon sets being covered, \(\delta\) is the deletion probability,
and \(c\) is the saving in the final coefficient \(1-c\).

| Covering coefficient \(K\) | \(\delta=2/(5K)\) | \(\sigma=12\delta/17\) | \(c=\delta/5\) | Sufficient \(N\) |
|---|---|---|---|---|
| 96 | \(1/240\) | \(1/340\) | \(1/1200\) | \(2^{512}\) |
| 3600 | \(1/9000\) | \(1/12750\) | \(1/45000\) | \(2^{512}\) |

*Proof of the theorem.* Set \(M=\lfloor N/(1-\delta-\delta^2)\rfloor\),
\(m=\sqrt M\), and \(k_0=\lceil(1-\sigma)m\rceil\). Then
\(N\le M\le2N\) and \(m\ge m_0=2^{256}\). For \(K=96\) the input
requires \(\sigma\le 1/100\) and \(m\ge10^{14}/\sigma^2\).
For \(K=3600\) it requires \(\sigma\le1/1001\) and
\(m\ge10^5/\sigma^2\). These hold in their respective rows. Every
Sidon set of size \(k_0\) lies in some \(C_1(T)\) of size at most
\((1+K\sigma)m<2m\), and in both constructions we may bound the
fingerprint size by \(2qm\), where
\[
 q^3=\frac{3240000\log M}{\sigma m}.
\]
For 96 this is §5 of the large-deficit proof with cutoff
\(10^{-4}\sigma m\). For 3600 the stability proof gives the
smaller cube bound \(3240000\log M/(499\sigma m)\) from its
\(h\ge499\sigma M\). Counting fingerprints by
\(\sum_{j\le\lfloor2qm\rfloor}M^j\le M^{\lfloor2qm\rfloor+1}\)
bounds the logarithm of the number of containers, divided by \(m\), by
\[
 B_m=2(3240000/\sigma)^{1/3}(\log M)^{4/3}m^{-1/3}
       +(\log M)/m .
\]
[Covering with coefficient 96](../upper-large-deficit/NOTES.md) ·
[Covering with coefficient 3600](../upper-stability/NOTES.md)

Let \(g=\delta-\sigma-K\sigma\delta=\delta/85\). Since
\((1-2\delta)m+\delta|C|\le(1-\sigma-g)m\),
it suffices to have \(e_m\le g/2\) to use (1) with \(s=g/2\).
The union bound over the original containers then gives probability
at most \(\exp(-g^2m/8)<1/4\) of any retained Sidon set of size
\(k_0\), provided \(B_m+P_m/m\le g^2/8\).

Here are common rational bounds verifying these comparisons throughout
the two ranges. The functions \(m^{-a}(\log m)^b\) decrease when
\(\log m>b/a\) for \(a>0,b\ge0\), by differentiation. All the ratios
in \(B_m+P_m/m\) decrease on \(m\ge m_0\), using \(\log M=2\log m\).
At \(m_0\) use \(\log 2<1\), \((3240000/\sigma)^{1/3}\le2^{12}\),
\((\log M)^{4/3}\le512^{4/3}=2^{12}\), and
\(m_0^{-1/3}<2^{-85}\). Thus
\[
 B_m+P_m/m\le 2^{-60}+512\,2^{-256}+96\cdot256\,2^{-64},
 \qquad e_m\le52\,2^{-32}+64\,2^{-64}.
\]
The first right side is below \(g^2/8\) and the second is below
\(g/2\) even at \(g=1/765000\). Also \(g^2m_0/8>2>\log 4\).

Delete independently in all of \([1,M]\). The surviving size has
mean \((1-\delta)M>N+\delta^2 N-1\) by the floor bound, and variance
at most \(2N\delta\). Here \(\delta^2N\ge2\), and Chebyshev gives
probability at most \(8/(\delta^3 N)<1/4\) of fewer than \(N\)
survivors. Some outcome therefore has at least \(N\) survivors and
no Sidon subset of size \(k_0\). For the final threshold,
\[
 (1-c)^2(1-\delta-\delta^2)-(1-\sigma)^2
 =\frac{\delta}{85}
   -\left(\frac{14}{25}+\frac{144}{289}\right)\delta^2
   +\frac{9-\delta}{25}\delta^3
 >\frac{\delta}{85}-2\delta^2>0 .
\]
Here \(\delta\le1/240\). Since \(M(1-\delta-\delta^2)\le N\), trimming to any \(N\) of the
survivors gives maximum Sidon size at most
\(k_0-1<(1-\sigma)m<(1-c)\sqrt N\), as claimed. \(\square\)

**Smaller threshold for \(K=96\).** Take \(N\ge2^{362}\) and
\(m_*=2^{181}\). Now \(m\ge m_*\), \(g=1/20400\), and the host-size
and survivor-size conditions still hold at these lower endpoints.
Use the same monotonicity test above. At \(m_*\),
\(\log 2<7/10\) (the cubic Taylor sum for \(\exp(7/10)\) exceeds 2),
\(\log M<256\), and \((3240000/\sigma)^{1/3}<2^{11}\).
Consequently \(B_{m_*}\le2^{-37}+256\,2^{-181}\), using
\(256^{4/3}<2^{11}\) and \(m_*^{-1/3}<2^{-60}\).
Since \((19/16)^4<2\), direct rational comparisons give
\[
 B_m+P_m/m\le 2^{-37}+256\,2^{-181}
      +\frac{96\cdot181\cdot7\cdot16}{10\cdot19\cdot2^{45}}
      <\frac1{3329280000}=\frac{g^2}{8},
 \qquad
 e_m\le52\,2^{-22}+64\,2^{-45}<\frac1{40800}=\frac g2 .
\]
Also \(g^2m_*/8>2\), \(\delta^2 2^{362}>2\), and
\(\delta^3 2^{362}>32\). The two probability bounds and trimming
argument therefore give the same strict coefficient \(1199/1200\).
[Paper and proof of the covering estimate](../paper/gap.pdf)

## 5. The transversal question

Let \(H\) be the conflict hypergraph of \(C\), let
\(t=\tau(H)=|C|-\alpha_{\rm Sidon}(C)\), and let \(H_D\) be induced
on \(C\setminus D\). The exact identity
\[
 \mathbb E[t-\tau(H_D)]=\mathbb E X_C+\delta|C|-\alpha_{\rm Sidon}(C)
\]
and (2) give an individual bound on the expected drop,
\[
 \mathbb E[t-\tau(H_D)]\le
 2\delta t+(1-2\delta)(m-\alpha_{\rm Sidon}(C))
       +(e_m+\sqrt{P_m/m})m .
\]
The term involving the original Sidon maximum identifies the remaining
gap in the stronger proposal \(\mathbb E[t-\tau(H_D)]=O(\delta t)\)
for every canonical container. A seed is only required to have
\((1-\sigma)m\) points, so this term can be as large as \(\sigma m\).
The small vertex-cover witness in §3 is for a terminal *graph*.
Whether the original hypergraph has such a witness with a quadratic
error, or admits an unbounded drop ratio, remains open. The proved
quadratic estimate (3) at the interval scale already gives the
explicit upper bounds in the theorem.

The interval supplies the difference estimate in §2. The rank-four
counterexamples in the earlier deletion notes have exponentially long
integer realizations. Bailleul and Riblet prove the lower coefficient \(1/(3\sqrt3)\).
The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$.
A broader literature and priority check remains open.
[Integer obstruction](../hypergraph-deletion/NOTES.md) ·
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338) ·
[Bailleul and Riblet](https://arxiv.org/abs/2605.03181)

## Reproducing the checks

From the repository root run

    python3 -B experiments/erdos530/upper-canonical-deletion/check.py

The checker uses rational arithmetic for both rows and the
\(N\ge2^{362}\) threshold for \(K=96\), checks the exact
short-difference counts on small integer sets, and exercises the graph
refinement and vertex-cover statements on finite examples. These are
checks of the paper argument. The repository Lean check covers its
existing formal declarations.
