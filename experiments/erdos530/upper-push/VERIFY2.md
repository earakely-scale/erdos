# Independent check of the squared-marginal bound for Erdős #530

**Overall verdict.** The paper argument gives
\(\limsup_{N\to\infty}\ell(N)/\sqrt N\le\sqrt{2/3}\), where \(\ell(N)\)
is the minimum, over \(N\)-point sets of reals, of the size of a largest
Sidon subset.
Both finite bounds also pass. The tighter numerical test is the \(q=1/64\)
row. Its target exceeds the mean bound and the record allowance by more
than \(0.000000319029\,\sqrt M\), against \(0.00000025\,\sqrt M\)
needed for concentration. I derived §§1–5 and ran their exact checks from
the argument and its cited inputs before opening the earlier reviews.
The finite-clique check accompanies the subsequent comparison.
[Proposed bound](NOTES.md) · [Independent checker](verify2.py)

## 1. Lemma 1 holds for every selection rule

Let \(I\) be an independent set selected inside a Bernoulli-\(q\) induced
subgraph of a finite simple graph \(G\). Selection requires retention, so
\(0\le p_v=\Pr(v\in I)\le q\).
For fixed weights \(w_v\ge0\), write \(W=\sum w_v\) and let \(\tau_w,\alpha_w\)
be minimum cover weight and maximum independent weight. They sum to the
total weight of the graph under consideration.

For integer weights, replace each vertex by an independent class of \(w_v\)
copies, joining neighboring classes completely. A maximum independent set
can take all copies of each class it meets. Thus the ordinary cover number
of the expansion of \(J\) is \(\tau_w(J)\) for every induced \(J\).
The expansion has an induced witness \(T\) on at most \(2\tau_w(J)\)
copies with the same cover number. To see the witness bound, take a
vertex-minimal induced witness of cover number \(t\). If it has more than
\(2t\) vertices, its maximum independent set is larger than its complement.
Take a minimal Hall-deficient subset \(A\) of that independent set, with
neighborhood \(B\). For \(a\in A\), a matching from \(A\setminus\{a\}\)
onto \(B\) forces any cover after deleting \(a\) to spend at least \(|B|\)
vertices in \(A\cup B\). Replacing those vertices by \(B\) covers the
original witness for the same or lower cost, contradicting minimality.
[Cover witness, §3](../upper-canonical-deletion/NOTES.md)

A cover after deletion of the whole class of \(v\), restricted to \(T\)
and supplemented by that class's copies in \(T\), covers \(T\). Summing
this comparison over \(v\in J\) gives
\[
 \sum_{v\in J}\big(\tau_w(J)-\tau_w(J-v)\big)\le |T|\le2\tau_w(J).
\]
Sample the **original vertices** independently at retention \(b\).
For \(F(b)=\mathbb E\tau_w(G_b)\), differentiate once in each site's
retention parameter and then set all parameters equal to \(b\).
Multiplication by \(b\) restricts each deletion increment to the event
that its site is present. Hence \(bF'(b)\le2F(b)\).
The derivative of \(F(b)/b^2\) is nonpositive, so
\(F(b)\ge b^2\tau_w(G)\) for \(0<b\le1\). Taking complements gives
\(\mathbb E\alpha_w(G_b)\le b^2\alpha_w(G)+b(1-b)W\).
Homogeneity covers rational weights and continuity covers real weights,
since every maximum is over finitely many linear functions.
[Unweighted differentiation argument](../upper-deletion-constant/NOTES.md)

Thin first with probability \(q/a\) and then with \(a\in[q,1]\).
For each first-stage graph \(J\), \(\alpha_w(J)\le\alpha_w(G)\).
Averaging its total weight over the first stage gives \(qW/a\).
The composite sample has the Bernoulli-\(q\) law. The weighted mean
therefore bounds \(\sum w_vp_v\) by \(a^2\alpha_w(G)+q(1-a)W\).
Put \(h=q(1-q)\). At \(0\le u\le h\), use \(a=1-u/q\) and restrict
the weights to vertices with \(p_v>u\). These are deterministic weights.
Subtracting \(u\) times their total gives
\[
 T(u):=\sum_v w_v(p_v-u)_+\le(1-u/q)^2\alpha_w(G).
\]
For \(p\le q\), the part of \(2\int_0^q(p-u)_+\,du=p^2\) above \(h\)
equals \((p-h)_+^2\le(q-h)(p-h)_+\). Thus the required square sum is
bounded by \(2\int_0^hT(u)\,du+(q-h)T(h)\). Integration of the quadratic
upper bound, or exact Simpson quadrature at \(0,h/2,h\), gives
\[
 d(q)=\frac{h}{3}\big[1+(1+q)^2+q^2\big]+(q-h)q^2
     =\frac{2q+q^4}{3}.
\]
This proves \(\sum_v w_vp_v^2\le d(q)\alpha_w(G)\). Also
\(3(d(q)-q^2)=q(1-q)^2(q+2)\), so \(0\le p_v/\sqrt{d(q)}\le1\)
for \(0<q<1\).

## 2. The packing bounds apply to every independent seed

At level \(L\ge12\), let \(n_0\) bound the initial container size with
\(L^2\le n_0\). At termination the graph degree is below \(L\). The
number of edge-free additive four-sets on all terminal vertices is at
most \(Q=n_0L^3\). Indeed the active ones number at most \(n_0L^3/4\),
and at most \(2n_0L^2/3\) stored triples have at most three completions
apiece. Including four-sets containing an edge adds at most
\((n_0L/2)3n_0\), since an edge and a third point determine at most
three fourth points. [Five stopping rules](../upper-canonical-deletion/NOTES.md) ·
[Global counts, §1](../upper-slope/NOTES.md)

For any independent \(S\), let \(r_S(j)\) count pairs of positive
difference \(j\). Among the comparisons counted by
\(\sum_{j>0}\binom{r_S(j)}2\), a four-set supplies at most two disjoint
comparisons. A shared endpoint gives a three-term progression. If there
are \(t_a\) progressions centered at \(a\), then
\(t_a\le1+\binom{t_a}2\). Two distinct outer pairs centered there give
a four-set whose equal pair sum determines \(a\) uniquely. All four-sets
in \(S\) are edge-free. Consequently the positive-difference excess is
at most \(|S|+3Q\le4Q=:V\). The same comparison count on all of \(U\),
using its full four-set bound, gives the following estimate for the
ordered sum counts \(r^+_U\).
\[
 \sum_j r^+_U(j)^2=|U|^2+2\sum_{j>0}r_U(j)^2
 \le 2n_0^2+4n_0+12(Q+3n_0^2L/2)\le39n_0^2L.
\]
Cauchy–Schwarz over the sums \(2a\)
for \(a\in U\) bounds the number of ordered progressions, including
diagonals, by \(P=\sqrt{39n_0^3L}\). [Excess (3) and energy estimate](../upper-deletion-sharper/NOTES.md)

For the local bound, take \(t\) disjoint pairs in \(S\) having the same sum
or the same positive difference. Pairing the pairs makes \(\binom t2\)
distinct edge-free four-sets. At most \(t(L^2-1)/2\) are active by the
degree at each matched pair. Each of the others contains a stored triple
with one complete matched pair. Its third vertex determines the other
pair in this fixed matching, giving at most \(t(L-1)\) more four-sets.
Hence \(t\le L^2+2L-2\) for \(t>0\). Sum pairs form a matching apart
from a possible diagonal. Edges of a fixed positive difference form
paths and split into two matchings. Both the ordered sum counts and the
nonzero signed difference counts are thus bounded by \(J=3L^2\).
Only a Sidon seed in the outer reduction below uses \(J=2\).
[Multiplicity bound, §1](../upper-sharper-threshold/NOTES.md)

Here is my count for the discarded incidences in (7). Write \(B\subseteq
U\setminus S\), \(t=|B|\), and \(E=tL\), which bounds the number of
graph edges on \(S\cup B\) since each touches \(B\). Suppose \(H\ge1\)
and \(2tJ\le H^2\).

* Distinct integer isometries have images of \(S\) meeting in at most
  \(J\) points. Their relative map is a nonzero translation or a
  reflection, so its coincidences prescribe a signed difference or a
  sum. For each of \(l\) maps hitting \(B\) in at least \(H\) image
  points, mark \(h'=\lceil H\rceil\) such points. Cauchy–Schwarz on the
  mark counts gives \((lh')^2\le t(lh'+l(l-1)J)\), hence
  \(l\le2t/H\). Adjoin the inverse maps. Outsiders in at least two
  listed images of \(S\) number at most \(8t^2J/H^2\). Discard their
  incidences, at cost at most \(8t^2J|S|/H^2\). For each remaining
  outsider at most one listed map sends it into \(S\), by inverse closure.
* Discard incidences that are graph edges, at cost at most \(E\).
  First compare an incidence at a seed distance with a representing
  seed pair. Then compare two distinct cross incidences at the same
  unsigned distance. Shared endpoints give progressions. At four
  distinct endpoints, charge the comparison to an edge-free four-set,
  if possible. Otherwise, for the seed comparison, an edge touches the
  outsider. For the cross comparison, an edge between the two outsiders
  can likewise be charged. In both cases the other two vertices are
  seeds and have one of at most three prescribed sums or signed
  differences, giving at most \(3J\) completions per edge. Six orderings
  per progression and 24 per four-set suffice. Charging one incidence
  in the first comparison and two in the second costs at most \(18P\),
  \(72Q\), and \(216EJ\) in these three categories.
* A remaining comparison \((x,a),(y,c)\), with \(x,y\) outside, has a
  crossed edge \(xc\) or \(ya\). There is a unique isometry with
  \(g(x)=c,\ g(a)=y\). For fixed \(xc\) and a sign, an unlisted map
  gives fewer than \(H\) choices of \(a\) since \(g(a)\in B\). Allow
  both signs, both crossed-edge roles by inversion, and both discarded
  incidences. This costs at most \(8HE\). In the remaining comparisons
  the single possible listed map at \(x\) determines the entire partner
  \((g(a),g(x))\). Thus each remaining distance occurs at most twice,
  and the seed comparisons have removed all incidences at seed distances.

These counts fit
\[
 D=8t^2J|S|/H^2+E(1+300J+8H)+48P+100Q.
\]
They use independence of \(S\) at the four-set and edge counts. For each
seed the discarded incidences may be chosen afresh. [Distance packing (7), §3](../upper-deletion-sharper/NOTES.md)

## 3. Lemma 2 and the weighted sliding window hold

For any set \(A_0\) of positive distances let \(w_v\) count other
vertices of \(U\) at one of those distances from \(v\). On an independent
seed, \(\sum_{v\in S}w_v\) counts each internal pair twice and each cross
incidence once. With \(D_S\) the set of its positive differences, the
internal contribution is at most \(2|A_0\cap D_S|+2V\). The kept cross
contribution is at most \(2|A_0\setminus D_S|\), and restoring all drops
costs at most \(D\). Maximizing gives
\(\alpha_w(G)\le2|A_0|+2V+D\) for the same \(V,D\) across seeds.

Put \(s_v=p_v/\sqrt{d(q)}\) and \(R_j=\sum_{x-y=j}s_xs_y\).
Choose \(A_0=\{j>0:R_j>1\}\). Summing \(2s_xs_y\le s_x^2+s_y^2\)
over pairs at these distances gives \(2\sum_{A_0}R_j\le\sum_vw_vs_v^2\).
Lemma 1 bounds the latter by \(\alpha_w(G)\). Subtracting \(2|A_0|\)
yields \(2\sum_{j>0}(R_j-1)_+\le2V+D\). Unit weights in Lemma 1 also
give \(\sum s_v^2\le\alpha(G)\le|U|\). The products here are products
of deterministic marginals, so this step allows any dependence among
vertices of the selected independent set.

For real \(b>0\), put \(f(t)=\sum_{v\in U}s_v{\bf1}_{[v,v+b)}(t)\).
Its support lies in an interval of length at most \(M+b\).
Cauchy–Schwarz and the overlap lengths of two windows give
\[
 \frac{b^2(\sum s_v)^2}{M+b}
 \le\int f^2=b\sum_v s_v^2+2\sum_{j>0}(b-j)_+R_j .
\]
Since \(j\) runs over positive integers, the right rectangles satisfy
\(\sum_{j\ge1}(b-j)_+\le\int_0^b(b-t)\,dt=b^2/2\), including \(b<1\).
The error from \(R_j>1\) is at most \(2b\sum_j(R_j-1)_+\).
Division by \(b^2\) gives exactly
\[
  \frac{(\sum_v p_v)^2}{d(q)(M+b)}
       \le 1+\frac{|U|+2V+D}{b}.
\]
[Weighted window (5)](../upper-deletion-sharper/NOTES.md)

## 4. Concentration, exact host size and the two limits pass

Write \(m=\sqrt M\). Fix \(0<q<1\) and \(\sqrt{d(q)}<k<1\). The first
outer reduction starts with \(\lceil m^{7/8}\rceil\) points of a Sidon
target of size \(\lceil km\rceil\). This is possible eventually for
every fixed \(k>0\). The difference graph of this seed reduces the
container to \(6m^{9/8}\) sites. More explicitly, with seed size \(h\)
and \(u\) remaining sites, collisions of the sums of a seed and a site
give \(hu+2e\ge h^2u^2/(2M)\). Above \(4M/h\) a positive maximum-degree
query removes a fraction at least \(h^2/(4M)\). This costs at most
\(1+4M\log M/h^2\) positive queries. The seed and recorded answers
determine the output. [Outer construction, §1](../upper-slope/NOTES.md)

Refining at \(L_1=\lceil m^{1/4}\rceil\) records at most \(72m^{7/8}\)
sites. A Sidon seed of size \((k+o(1))m\) remains. Against
\(\lceil 3m/k\rceil\) outsiders, (7) with \(J=2,\ H=m^{5/8}\) has
\(D=O_k(m^{15/8})\). There are at most \(2M+D\) cross incidences,
whereas this choice would give \((3+o(1))M\). Thus the outer container
has size \(\le A m\) for a fixed \(A=A(k)\). Each stage uses
\(\exp(o(m))\) transcripts, since the seed and all query records so far
have \(O_k(m^{7/8})\) sites for large \(m\). The queries follow the
entire target, and positive answers are recoverable from the record.
[Refinement and replay](../upper-sharper-threshold/NOTES.md)

Refine the whole outer container once more at \(L=\lceil m^{1/8}\rceil\).
The final record \(F\) has size \(\le12Am/L=o(m)\), with
\(\exp(o(m))\) possibilities. In its graph \(H=m^{3/4}\) meets
\(2|B|J\le H^2\) eventually since \(J=O(m^{1/4})\). Uniformly in the
graphs and seeds, \(Q=O_A(m^{11/8})\), \(P=O_A(m^{25/16})\),
\(D=O_A(m^{15/8})\). Select a maximum independent set after retention
with a fixed tie order. Then \(\sum p_v=\mathbb E\alpha(G_q)\).
In Lemma 2 take \(b=\epsilon M\). First let \(M\) tend to infinity and
then \(\epsilon\) to zero. This bounds the limsup of the maximum
normalized mean across graphs by \(\sqrt{d(q)}\).

A surviving target in a specified pair forces
\(\alpha(G_q)\ge\lceil km\rceil-|F|\). Deterministic pairs can be listed
before sampling the host. For all large \(M\), this event requires an
excess over the mean of at least \(\eta m\), for instance
\(\eta=(k-\sqrt{d(q)})/3>0\). Flipping one of the at most \(Am\)
independent site bits changes the *size* of a maximum independent set
by at most one. Bounded differences gives probability at most
\(\exp(-2\eta^2 m/A)\) per nonempty graph. Empty graphs cannot reach
the target. Summing over the pairs costs \(\exp(o(m))\). This calculation
allows arbitrary correlations between different pairs' events.
[Bounded differences, Proposition C1](../upper-new-lever/NOTES.md)

For \(M=\lfloor N/q\rfloor\), \(Mq\le N<(M+1)q\le N+q<N+1\).
The ratio of consecutive binomial probabilities puts a mode at
\(\lfloor(M+1)q\rfloor=N\), giving probability at least \(1/(M+1)\).
The bad-event probability is eventually smaller, so an exact \(N\)-site
host exists with Sidon maximum \(\le\lceil km\rceil-1<km\).
This gives a limsup at most \(k/\sqrt q\) for integer hosts, hence also
for the minimum over real hosts. First send \(k\downarrow\sqrt{d(q)}\)
at fixed \(q\). The resulting bound \(\sqrt{(2+q^3)/3}\) holds for
each positive \(q<1\). Its infimum is \(\sqrt{2/3}\). The threshold
in \(M\) is allowed to depend on \(q,k\) throughout.

## 5. Both explicit finite rows pass

Take \(m\ge 2^{512}\), \(w=m^{1/16}\), \(A=24\) and
\(\epsilon=10^{-8}\). The independent arithmetic starts from raw counts
in (7). The following are upper envelopes, valid for real \(m=\sqrt M\).

| Pass | \(n_0\) | \(L\) upper bound | \(J\) | \(Q\) | \(P\) | \(H\) |
|---|---:|---:|---:|---:|---:|---:|
| Outer refinement | \(6w^{18}\) | \(2w^4\) | \(2\) | \(48w^{30}\) | \(160w^{29}\) | \(w^{10}\) |
| Final refinement | \(Aw^{16}\) | \(2w^2\) | \(12w^4\) | \(8Aw^{22}\) | \(1040w^{25}\) | \(w^{12}\) |

Both levels exceed 12, \(L^2\le n_0\), and the entries for \(P\) satisfy
\(P^2\ge39 n_0^3 L\). In particular \(1040^2\ge78\cdot24^3\).
At outer seed density \(1/10\), the first difference-graph seed fits,
and \(2w^{14}+1+4w^4\log M+4w^{18}\le6w^{18}\) bounds the first
container. The first refinement records a fraction at most
\(72/w^2\le0.005\). Because both targets exceed \(m/10\), take a
Sidon seed of size \(\lceil m/10\rceil-|F_1|\ge0.095m\). If there
were \(22m\) or more outsiders, use \(\lceil22m\rceil\le23m\).
The heavy-map hypothesis follows from \(92\le w^4\). With \(|S|\le m\),
the first row in (7) gives
\[
 D_{\rm out}/M\le 8464w^{-4}+46(601w^{-12}+8w^{-2})
                      +7680w^{-3}+4800w^{-2}\le281\cdot10^{-18}.
\]
But \(22(0.095)=2.09>2+D_{\rm out}/M\). Thus the outer container has
size at most \(Am\), since the seed and record together use at most \(m\).

In the final row use \(|S|,|B|\le Am\). The heavy-map condition follows
from \(24A\le w^4\). In units of \(M=w^{32}\), (7) gives
\[
 D/M\le96A^3w^{-4}+2A(w^{-14}+3600w^{-10}+8w^{-2})
                +48(1040)w^{-7}+800Aw^{-10}.
\]
Adding \(A w^{-16}+64A w^{-10}\) accounts for \(|U|+2V\).
The total is at most \(209\cdot10^{-19}<\epsilon^2\). Lemma 2 with
\(b=\epsilon M\) therefore gives \(\mathbb E\alpha(G_q)/m\le
(1+\epsilon)\sqrt{d(q)}\).

For the number of pairs, bound the first seed count by
\(({\rm e}M/h)^h\) and its query records by \(M^{\lfloor1+4w^4\log M\rfloor+1}\).
In a refinement of \(n\) sites at level \(L\), the first two rules
together spend at least \(L\) vertices per positive answer, the next two
insert at least \(L^2\) edges per positive among at most \(2nL\)
insertions, and the last inserts at least \(L^3\) triples per positive
among at most \(6nL^2\). They record at most \(2n/L,4n/L,6n/L\) sites
respectively. Weighting each recorded site by \(12/L\) in the binomial
sum gives log count at most \((12n/L)(1+\log(L/12))\). Apply it first
with record fraction \(72/w^2\) and then with \(f=12A/w^2\).
Including \(\log(M+1)\le2\log M\), the normalized total is at most
\[
 \frac{2(1+\tfrac98\log m)+72(1+\tfrac14\log m)
                   +12A(1+\tfrac18\log m)}{w^2}
 +\left(\frac4m+4m^{-3/4}\log M\right)\log M
 \ \le\ 1113\cdot10^{-18}.
\]
The terms \(4\log M/m\) cover the query record rounding and exact host
size. Using both sides of \(x\le\lceil x\rceil\le2x\) accounts for
ceiling the levels in the count and packing estimates. Each normalized
error is a positive sum of decreasing negative powers, possibly with
factors \((\log m)^j\). For \(m^{-a}(\log m)^j\) it suffices that
\(\log m>j/a\), and the largest such ratio here is 8. At the lower
endpoint use \(1/2<\log 2<7/10\) by integration of \(1/t\) and the
cubic exponential lower bound. Thus the rational checks apply throughout
both rows. [Transcript count (12)](../upper-slope/NOTES.md)

| \(q\) | \(d(q)\) | \(k\) | Lower bound on \(k-f-(1+\epsilon)\sqrt{d(q)}\) | Coefficient \(c\) | Host and cutoff |
|---:|---:|---:|---:|---:|---|
| \(1/2\) | \(17/48\) | 0.595122 | \(2958336\cdot10^{-12}\) | 0.84163 | \([2N]\), \(N\ge2^{1023}\) |
| \(1/64\) | \(174763/16777216\) | 0.10206249 | \(319029\cdot10^{-12}\) | 0.81650 | \([64N]\), \(N\ge2^{1018}\) |

Both gaps exceed \(g=1/4000000\). The tail rate per \(m\) is
\(2g^2/A=1/192000000000000>5.2\cdot10^{-15}\), strictly above the
log count including host size. Both reciprocals \(1/q\) are integers,
so \(M=N/q\) and \(m\ge2^{512}\) is equivalent to \(N\ge q2^{1024}\).
In both cases
\(k^2<qc^2\), giving the claimed **strict** bound \(c\sqrt N\) for an
exact \(N\)-point host.

Run the checker from this directory with standard-library Python.

~~~sh
python3 -B verify2.py
~~~

It evaluates the quadratic integral exactly, checks the two polynomial
identities at five distinct rational points (degree at most four), and
rebuilds the finite inequalities from integer and rational inputs.
A seven-site example also runs through all retained subsets and every
independent seed, including ones with repeated differences, at three
retentions. The overall bound and the finite rows in this review are
paper results with exact arithmetic checks. The repository also has
Lean proofs of intermediate implications, including squared marginals
from a threshold bound and an integer-width window bound from packing
and squared marginals. [Squared marginals](../../../ErdosSwarm/Erdos530Marginal/SquaredMarginals.lean) ·
[Marginal window](../../../ErdosSwarm/Erdos530Marginal/MarginalWindow.lean)

## Comparison with the first verification

I agree with its verdict on both lemmas, packing for arbitrary independent
seeds, concentration at fixed \(q\), the limsup, and both finite rows.
I found two corrections to details of that review. [First verification](VERIFY.md)

* **Step 5, finite clique example.** In a clique of size \(n\) with unit
  weights, choosing the first retained vertex gives marginals
  \(p_i=q(1-q)^{i-1}\). Their squared sum is
  \(q[1-(1-q)^{2n}]/(2-q)\). The value \(q/(2-q)\) quoted there is
  its limit as \(n\) grows. For \(K_2\) at \(q=1/2\), the sum is
  \(5/16\), the limit is \(1/3\), and both are below \(d(1/2)=17/48\).
  Lemma 1 follows from the threshold integral independently of this
  illustration. The later red team also identifies the clique limit
  correctly. [Red team, §A1](REDTEAM.md)
* **Step 14, first query record.** With \(y_0=1+4m^{1/4}\log M\) as in
  the cited covering, the factor used to derive (12) is
  \(M^{\lfloor y_0\rfloor+1}\). The review quotes \(M^{y_0+2}\).
  Combining the source's exponent with \(M+1\le M^2\) gives the
  displayed \(4\log M/m\) rounding allowance in §5 above. The original
  transcript bound and the two concentration comparisons hold as stated.
  [First reduction and (12)](../upper-slope/NOTES.md)

For step 15 I also reran the shipped checker after the independent
derivation. Its output matched the stored log byte for byte, including
the older one-stage and two-stage optimization brackets. The proof
above uses the squared-marginal inequality directly. [Shipped checker](check.py) ·
[Stored output](check.log)

## Source context

Phal and Gemini's interval window identities and random-host construction
give the starting upper-bound method. Bailleul and Riblet give a lower
coefficient \(1/(3\sqrt3)\). The earliest source for \(2/(3\sqrt3)\)
in the supplied copies is the October 2026 sidon-palomar report, followed
by Park's independent proof. Literature comparison is limited to the
supplied offline copies. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Bailleul–Riblet](https://arxiv.org/abs/2605.03181) ·
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) ·
[Park](https://doi.org/10.5281/zenodo.24528338)
