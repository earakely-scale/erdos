# Smaller finite thresholds for Erdős #530

Write \([M]=\{1,\ldots,M\}\), \(m=\sqrt M\), and \(\ell(N)\) for the minimum, over
\(N\)-point real sets, of the largest size of a Sidon subset. Sidon sums include doubled
points. All logarithms below are natural.

**Theorem 1.** For every integer \(N\) at or above the indicated \(N_0\), there is an
\(N\)-element subset of \([2N]\) whose Sidon subsets all have size strictly less than
\(\gamma\sqrt N\). In particular \(\ell(N)<\gamma\sqrt N\).

| \(\gamma\) | Certified \(N_0\) | Simpler sufficient condition | Final container size divided by \(m\) |
|---|---:|---:|---:|
| \(117/118\) | 15036406656661827226044581419566551671930805047612 | \(N\ge 2^{164}\) | \(<1.273730\) |
| \(117/118\), retaining \(K=35/4\) | 80359010724890192733250116009184246669981727563651 | \(N\ge 2^{166}\) | \(<1+35/128\) |
| \(102/103\) | 67213899166173285376119139326144467207475176360602453760860 | \(N\ge 2^{196}\) | \(<1+35/128\) |

The previous sufficient powers were \(2^{480}\) and \(2^{720}\). Each integer \(N_0\) above is the
first that satisfies the four strict inequalities below within the stated host range and with
that row's parameters. The results are paper proofs with exact
computational certificates. [Previous finite bounds, Theorem 2](../upper-new-cover/NOTES.md)

From the repository root run

    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-threshold/check.py

The program rechecks the two imported geometric certificates at \(R=32\), the
17-centre certificate in §4, the graph moment calculation on 1,100 small labelled
graphs, and both sides of each integer cutoff. Python 3.10+, NumPy and SciPy suffice.
Linear solvers propose charges. All proof comparisons use integers or rational intervals.

## 1. The first family of containers

Put \(R=32,\ \kappa=31/32,\ k=\lceil\kappa m\rceil,\ r=7/25,\ v=1/1000\).
It suffices to cover each Sidon set \(I\) of size **exactly** \(k\). We work throughout
with \(m\ge 2^{74}>10^{14}R^2\), so \(k\le m\).

Run the signed window certificate at inverse deficit 32 and half-size parameter 62
with low-representation cutoff \(r\). Sections 1–5 of its proof bound the number of
\(x\in[M]\setminus I\) having fewer than \(rm/R\) ordered triples \(a+b-c=x\)
in \(I\) by \(124m/R\). In the geometric test the cutoff enters as the subtracted
term \(r g_*\) in (1) and (7). The existing exact row checker gives positive surplus
and a squared margin of at least \(22.128\) in every cell. We use its exceptional-point
bound and do the sampling below. [Signed count, window test and exceptional sets](../upper-large-deficit/NOTES.md)

For any of the other \(x\), take the distinct supports \(\{a,b,c\}\) of its triples.
They have two or three elements since \(x\notin I\). A three-element support determines
the negative entry by \(2c=a+b+c-x\), hence allows at most two orders. A two-element
support has the form \(2a-c=x\), with at most one choice of doubled entry.
A fixed point of \(I\) is in at most two supports. In the negative role it fixes
an unordered sum. In a positive role it fixes a nonzero signed difference, whose
ordered endpoints are unique in a Sidon set. Thus there are at least \(rm/(2R)\)
supports and each meets at most three others.

Sample \(T\subseteq I\) by independently retaining points with probability
\[
 p^3=\frac{2.01 R\log(4m/v)}{r m},\qquad \pi=0.97p .
\]
Here \(p<1/1000\). At \(m=2^{74}\) we have \(\log(4m/v)<86\) and
\(2.01R\cdot86/(r\,2^{74})<10^{-9}\). The ratio \(\log(4m/v)/m\) decreases
thereafter. Order the supports by decreasing size, and let
\(A_i\) mean that the whole \(i\)-th support is sampled. Condition on failure of the
earlier events with supports disjoint from \(i\), an event \(D\) independent of \(A_i\).
For any earlier intersecting support \(j\), its difference from support \(i\) contains
at least one point. Under \(A_i\), fixing those further bits to one can only decrease
the probability of the decreasing event \(D\). Hence
\(\Pr(A_j\mid A_i,D)\le p^{|\mathrm{supp}(j)\setminus\mathrm{supp}(i)|}\le p\).
A union bound over at most three neighbours gives
\(\Pr(A_i\mid\bigcap_{j<i} A_j^c)\ge\Pr(A_i)(1-3p)\).
Indeed the joint probability of \(A_i\) and failure of these neighbours given \(D\)
is at least this quantity, and conditioning on their failure divides by a number at most one.
Consequently the probability of missing every support at this \(x\) is at most
\[
 \exp\{-p^3(1-3p)r m/(2R)\}\le v/(4m).
\]
The expected number of such missed points is at most \(vm/4\).
Also \(\mathbb E|T|=kp\le0.969pm\) and \(\operatorname{Var}|T|\le pm\).
The probability of \(|T|>\pi m\) is at most \(10^6/(pm)<1/4\) since
\(pm>m^{2/3}>4\cdot10^6\). Markov's inequality for the missed points gives a
choice with \(|T|\le\pi m\) and at most \(vm\) misses.

The one-point extension set \(C=\{x:T\cup\{x\}\text{ is Sidon}\}\) contains \(I\),
and any sampled support excludes its \(x\). Thus \(|C|-k\le O_0m\) with
\(O_0=124/R+v\). The logarithm of the number of initial containers divided by \(m\)
is at most
\[
 H_0=\pi(1+\log(m/\pi)).
\]
Indeed \(\sum_{j\le\pi m}\binom{M}{j}\le(\pi/m)^{-\pi m}(1+\pi/m)^M\).
This uses the fingerprint construction of Phal and Gemini. [Phal and Gemini, Lemma 4.4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## 2. Recording a graph refinement

Each of three passes starts afresh on its parent container \(C\supseteq I\).
Write \(o=(|C|-k)/m\). The pass uses integers \(D,P=2D,T,V\) with
\(D\ge3,\ T>P,\ V>2T\). Use the five deterministic query rules of the canonical
refinement in their given priority order with the triggers in the table.

| Rule | Trigger | Vertices recorded on yes |
|---|---|---:|
| 1 | graph degree at least \(D\) at a vertex | 1 |
| 2 | at least \(P\) stored triples through a pair | 2 |
| 3 | at least \(T\) stored triples through a vertex | 1 |
| 4 | at least \(2T\) active quadruples through a pair | 2 |
| 5 | at least \(V\) active quadruples through a vertex | 1 |

A quadruple here is a four-set with equal disjoint pair sums. A triple has at most
three completions. The original update rules and their invariant give a recorded set
\(F\subset I\) and a terminal graph \(G\) on \(U\subset C\setminus F\).
We have \(I\subseteq F\cup U\) and \(S=I\setminus F\) is independent and contains
no stored triple. The output container is \(F\cup U\). A recorded set reproduces the
queries from its parent, since a query \(P'\) received a yes exactly when \(P'\subseteq F\).
[Five rules, invariants and replay](../upper-canonical-deletion/NOTES.md#1-refining-a-container-into-graphs)

Write \(x=(|F\cup U|-k)/m\), so \(xm\) outsiders survive and \((o-x)m\) outsiders
are removed. For \(f=|F|/m\) we claim
\[
 \begin{split}
 d&=(D+P)/T+[3T+(P+3)(D+P)]/V,\\
 c_+&=(1/D+d)/(1-d),\\
 c_-&=[1/D+P/T+(2T+(P+3)P)/V]/(1-d),\\
 f&\le c_+o-c_-x .                                                   \tag{1}
 \end{split}
\]
All rows have \(d<1\). Before an edge insertion the degrees are below \(D\).
A rule-3 batch adds fewer than \(P\) edges at any vertex by rule 2, a rule-4 batch
adds at most three, and a single insertion adds one. Charge every inserted edge to
its first removed endpoint or to the final graph. Every final edge has an outsider,
of final degree below \(D\). The total insertions divided by \(m\) are therefore at most
\(E=(D+P)(o+f)-Px\).

Before a rule-5 batch the triple degrees at a vertex and a pair are below \(T\) and
\(P\). The batch adds fewer than \(2T\) at a vertex by rule 4 and at most three at
a pair by triple completion. At termination each stored triple contains an outsider
and each such vertex lies in fewer than \(T\) triples. Charging disappeared triples
to removed vertices or newly inserted edges bounds total triple insertions divided
by \(m\) by \(3T(o+f)-2Tx+(P+3)E\). Rules 1 and 2 charge their recorded vertices
to removed outsiders at cost at most \(1/D\) per outsider because \(P=2D\).
Rules 3 and 4 charge at least \(T\) **new** edges per recorded vertex, and rule 5 at
least \(V\) new triples per recorded vertex. Newness follows from the exclusion of
graph edges from stored triples and of both edges and stored triples from active
quadruples. Adding these three charges and solving for \(f\) gives (1).

For any fixed \(0<\rho<1\), the number of transcripts from a given parent with
specified output size has normalized logarithm at most
\[
 (c_+o-c_-x)\log(1/\rho)+(\kappa+1/m+o)\rho .                         \tag{2}
\]
Use the binomial sum on the vertices of \(C\) and \(\log(1+\rho)\le\rho\).
Retain only transcripts realised by a \(k\)-element Sidon set.

## 3. Packing isometries and counting discarded incidences

The same estimate applies in all three passes. Let \(B_0\subseteq U\setminus S\),
\(|B_0|\le\beta m\), and put \(H=\lceil h\sqrt m\rceil\) with \(h^2>2\beta\).
Call an integer isometry \(g(z)=\pm z+a\) heavy if \(|B_0\cap g(S)|\ge H\).
Images of \(S\) under distinct maps of the same sign intersect in at most one
point, by unique nonzero differences. For opposite signs at most two points
are possible, by unique unordered sums.

For each of the \(L\) heavy maps mark \(H\) of its points in \(B_0\). Cauchy–Schwarz
on the multiplicities of these marks gives
\((LH)^2\le |B_0|(LH+2L(L-1))\). Hence
\[
 L\le \frac{|B_0|H}{H^2-2|B_0|}
 \le \frac{\beta h}{h^2-2\beta}\sqrt m .
\]
The last quotient decreases with \(H>\sqrt{2|B_0|}\). Include the inverses of the
heavy maps. If there were \(j\) heavy translations and \(l\) heavy reflections the
list now has at most \(2j\) translations and \(l\) reflections. The sum of pair
intersection bounds for their images is at most
\(2j^2+l^2/2+4jl\le2(j+l)^2\).
Set aside the outsiders belonging to two or more images. Their number is at most
\[
 \theta m,\qquad \theta=2\left(\frac{\beta h}{h^2-2\beta}\right)^2.    \tag{3}
\]
At every other outsider at most one listed map sends it into \(S\), by inverse closure.

For any \(B\) among the remaining outsiders, one can discard at most \(m^2 b_m\)
incidences from \(B\times S\), where
\[
 b_m=\frac{4h\beta D+C_*}{\sqrt m}
       +\frac{\beta(17D+2V+12T+2)}{m},\qquad
 C_*\ge\sqrt{2\beta}+\beta\sqrt{1+\beta}.                             \tag{4}
\]
The remaining unsigned distances avoid the positive differences of \(S\) and have
multiplicity at most two. At a fixed \(x\in B\) every repeated incidence \((x,a)\)
has partner \((g_x(a),g_x(x))\) for one isometry \(g_x\). Here is the count, refining
the incidence lemma of the previous cover. [Original comparison and partner proof, §2](../upper-new-cover/NOTES.md#2-equal-unsigned-distances)

* The induced graph on \(S\cup B\) has \(e\le |B|D\) edges since \(S\) is independent.
  Drop the incidence edges. If a distance occurs in \(S\), its unique seed pair
  either contains the incidence endpoint \(a\), giving \(x=2a-u\), or forms a
  four-set with \(x,a\). In the first case the squared representation counts of
  \((2\cdot S)-S\) sum to at most \(2m^2\) by unique nonzero differences in \(S\).
  Cauchy–Schwarz on \(B\) costs at most \(\sqrt{2\beta}\,m^{3/2}\).
  In the second case a graph edge has the form \(xa_0\). Each such edge permits
  at most two quadruples by a prescribed seed sum or signed difference, and at most
  three incidence endpoints per quadruple. Charge at most \(6e\).
* Compare distinct incidences of equal distance in both orders. At a common outsider
  the possible seed endpoints sum to \(2x\), costing at most \(2|B|\).
  At a common seed endpoint \(a\) we have \(x+y=2a\). The squared representation
  counts for \((2\cdot S)-B\) sum to at most \(|S||B|+|B|(|B|-1)\) by unique nonzero
  differences in \(2\cdot S\). Summing on \(B\) costs at most
  \(\beta\sqrt{1+\beta}\,m^{3/2}\).
* For four distinct endpoints, a graph edge between the outsiders costs at most
  \(6e\) ordered comparisons, again by a prescribed seed difference or sum.
  The other possible graph edges are the crossed edges \(xa'\) and \(ya\).
  For a fixed \(xa'\) there are two choices of isometry taking \(x\) to \(a'\).
  If unlisted, each gives fewer than \(H\) completions \(a\in S,\ g(a)\in B\).
  Include the reversed orders for \(ya\). This costs at most \(4He\).
* In both four-set counts, charge the edge-free quadruples together. With one
  outsider, each additive four-set gives at most two incidence endpoints, since
  a sorted additive quadruple has just two equal-difference comparisons.
  With two outsiders and two seed entries it gives at most four ordered comparisons.
  Thus active quadruples cost at most \(2|B|V\) by the terminal degree at outsiders.
  Every other edge-free quadruple contains a stored triple, which must touch \(B\).
  There are at most \(|B|T\) such triples with at most three completions each.
  This costs at most \(12|B|T\).

Bad ordered comparisons are symmetric. Dropping the incidences occurring in them
costs at most their ordered count. Summing gives \(13e+4He+C_*m^{3/2}+2|B|+
2|B|V+12|B|T\), which implies (4). Every surviving comparison gives a listed map
sending \(x\) to \(a'\) and \(a\) to \(y\). By (3) it is unique at \(x\), forcing
the partner and giving distinct partner outsiders for distinct repeated incidences
there.

## 4. Three bounds on the number of outsiders

Use \(\xi=2^{-74}\) as an upper bound for \(1/m\). In pass \(i\) let
\[
 O_i=t_i+\theta_i+\xi,\quad
 f_i=c_{+,i}O_{i-1}-c_{-,i}O_i,\quad n_i=\kappa+O_{i-1}+\xi .
                                                                        \tag{5}
\]
The pass inputs \((t_i,\beta_i,C_*)\) are
\((9/8,1.14,6)\), \((1/2,0.51,6)\), and \((s/R,0.305,2)\) with \(s=9.749\).
All rows satisfy \(0<f_i<\kappa\), \(O_i<\beta_i\) and the condition on \(C_*\) in (4).

Inductively assume \(o\le O_{i-1}\). If the output has \(x>O_i\), (1) gives
\(|F|/m\le f_i\). There are enough outsiders to take a pool of
\(\lceil t_i m\rceil+\lfloor\theta_i m\rfloor\) points, within \(\beta_i m\).
After (3) choose \(B\) of size \(\lceil t_i m\rceil\). The following strict
contradictions prove \(x\le O_i\). Each next pass starts from the entire output
\(F\cup U\), including the previously recorded vertices.

**First pass.** There are \(\binom{|S|}{2}\) positive seed differences. At most
twice the number of other lengths can occur among the surviving incidences.
Thus \(|S||B|-b_m m^2\le2M-|S|(|S|-1)\). Since
\((\kappa-f_1)m\le |S|\le m\), it suffices that
\[
                    2+1/m+b_m <(\kappa-f_1)(t_1+\kappa-f_1).            \tag{6}
\]

For the next passes scale each position to \(u_x=R(x-1/2)/M\in[0,R]\), and put
\(\nu=(R/m)\sum_{a\in S}\delta_{u_a}\). For a kernel \(W\) write
\(E_W(\nu)=\iint W(y-z)\,d\nu(y)d\nu(z)\). The two grid arguments use measures of
mass at least \(A=31-10^{-5}\). If the seed measure has less mass, add a uniform
measure on \([0,R]\) of mass \(\Delta\le (R f_i-10^{-5})_+=:\Delta_i\).
For a nonnegative unit-integral kernel the added energy is at most
\((2|\nu|+\Delta)\Delta/R\le2\Delta\). The integral of any translate of \(W\)
against the added measure is at most \(\Delta/R\).

**Middle pass.** Use the even kernel
\(W(z)=\tfrac{3}{32}(1-|z|/8)_++\tfrac14(1-|z|)_+\), of integral one.
A good length is used at most twice, so each good incidence can score \(W/2\).
Sum over absent positive lengths by the decreasing right-endpoint bound, and subtract
the seed differences, each represented once. Counting both orders in the energy
adds the diagonal \(|S|W(0)\). After restoring discarded incidences, the average over
\(u_x,\ x\in B\), of
\[
 E_W(\nu)+16\int W(y-u_x)\,d\nu(y)
\]
is at most \(R+R^2W(0)(1/m+b_m)\). Indeed the coefficient before lowering it to 16
is \(R|B|/m\ge16\).

For every measure of mass at least \(A\) on \([0,32]\) and every centre, this expression
exceeds \(32+0.172\). To verify this, use a common uniform shift \(v'\in[0,1)\)
and round every position \(z\), including the centre, to \(\lfloor z+v'\rfloor\).
A pairwise difference rounds to its two neighbouring integers with the linear
interpolation probabilities. Both kernel terms, affine between integer knots,
therefore have their true value in expectation. At nodes \(0,\ldots,32\) the matrix
\(G_{jk}=W(j-k)\) is positive semidefinite because the broad tent is an interval-overlap
Gram matrix and the narrow term is nonnegative diagonal. For a rational vector \(a\) and centre \(i\),
let \(l=\min_j[(Ga)_j+8G_{ij}]\). For any nonnegative node mass \(u\) of mass
at least \(A\), expansion of \((u-a)^TG(u-a)\ge0\) gives
\(u^TGu+16(Gu)_i\ge 2Al-a^TGa\) if \(l>0\). The checker exhibits such charges
with lower bound greater than \(32+0.172\) for each of 17 centres, the other centres
following by reflection. Its integer matrix is \(256G_{jk}=3(8-|j-k|)_++64\,1_{j=k}\).
Allowing for the padding just described, the middle pass succeeds when
\[
              (2+1/2)\Delta_2+R^2W(0)(1/m+b_m)<0.172 .                \tag{7}
\]

**Final pass.** Use the unsigned-distance grid of the previous \(R=32\) cover
with \(s=9.749,\ c=0.013\), mesh \(1/24\), broad tent width 7 and narrow weight
\(8/25\). Its kernel has \(W(0)=(17/25)/7+(8/25)24\). Put
\(v(d)=\min(W(d)/2,c)\) and \(z(d)=W(d)/2+v(d)\).
Let \(\psi\) be the piecewise linear endpoint profile in that certificate, extended by
zero outside \([0,R]\). For every measure of mass at least \(A\), every centre \(t\)
and every isometry \(g\), the certified lower bound for
\[
 E_W(\nu)+2s\int [z(y-t)-v(y-t)\psi(g(y))]\,d\nu(y)+2cs^2\psi(t)
\]
exceeds \(R+2cs^2+0.018\). This uses its \(0.014\) allowance and its checked
\(0.004\) margin over 385 centres. The grid inequality depends on the mass and
the kernel alone. [Score inequality and full grid proof, §§3–4](../upper-new-cover/NOTES.md#3-charging-the-second-occurrence)

For the upper bound, a length with two surviving incidences spends \(W+2v\).
At each fixed \(x\), split each extra charge \(v\) into \(v(1-\psi(u_y))+v\psi(u_y)\)
using the partner outsider \(y\). The first terms total at most
\(c(|B|-\sum_{y\in B}\psi(u_y))\) because the partners at \(x\) are distinct.
For the second terms sum over all seed entries with the one isometry at \(x\).
The single charge \(W\) per length fits the absent-length sum of the middle pass.
These are the terms in the averaged upper bound of the cited equation (1). Restoring a
discarded incidence costs at most \(z(0)\), since its original positive score
is \(z(d)\). The bracket in the linear part is nonnegative and at most \(W\),
including the subtracted endpoint term. Thus padding costs at most
\((2+2s/R)\Delta_3\). Rounding \(R|B|/m\) down to \(s\) costs at most
\(2c(R/m)(2s+R/m)\) on the right. The third contradiction is
\[
 (2+2s/R)\Delta_3+R^2[W(0)/m+2z(0)b_m]+2c(R/m)(2s+R/m)<0.018 .       \tag{8}
\]
The size bound for the last graph with the vertices \(F\) added is \(am\), where
\(a=\kappa+O_3+\xi\). The three bounds on \(a\) in Theorem 1 follow from (3) and (5).

## 5. Independence number and deletion

In the **last** graph take any independent set \(J\subseteq U\), \(j=|J|\).
Its additive quadruple count \(e_J\) satisfies \(e_J\le jL\) with \(L=V/4+T\).
Indeed the terminal active degree gives at most \(jV/4\) active quadruples within
\(J\). The remaining quadruples contain triples from the stored family. At most
\(jT/3\) stored triples lie in \(J\), and each has at most three completions.

For \(d>0\) let \(r_d\) count the positive differences of length \(d\) in \(J\).
Let \(P_J\) count its three-term progressions. Distinct representations of a
difference either overlap in a progression or give one of the two comparisons of
a four-point additive quadruple. Hence
\(\sum_d(r_d-1)_+\le\sum_d\binom{r_d}{2}=P_J+2e_J\).
With \(p_c\) progressions of midpoint \(c\), two of them give a unique quadruple
of sum \(2c\). Thus \(\sum_c\binom{p_c}{2}\le e_J\), and Cauchy–Schwarz gives
\(P_J^2\le j(P_J+2e_J)\). In particular
\[
 j+2\sum_d(r_d-1)_+ \le j C_L,\qquad C_L=2+\sqrt{1+8L}+4L .
\]
For any real width \(w>0\), integrate the sum of the indicators of \([a,a+w]\)
over \(a\in J\). Cauchy–Schwarz on the enclosing interval of length \(M+w\), the
overlap length of each pair, and \(\sum_{d\ge1}(1-d/w)_+\le w/2\) give
\[
 \frac{j^2}{M+w}\le \frac j w+\frac2w\sum_d(1-d/w)_+ r_d
 \le 1+\frac{j C_L}{w}.
\]
For \(j>0\) choose \(w=\sqrt{M j C_L}\), obtaining \(j\le m+\sqrt{j C_L}\).
Solving this inequality (also valid at \(j=0\)) gives
\[
 j/m\le 1+u,\qquad
 u=\frac{C_L}{2m}+\sqrt{\frac{C_L}{m}+\frac{C_L^2}{4m^2}}.           \tag{9}
\]
This uses the sliding-window argument on the last graph itself. [Canonical interval lemma, §2](../upper-canonical-deletion/NOTES.md#2-independent-sets-in-the-terminal-graphs)

**Lemma 2 (graph exponential moment).** Retain each vertex of any finite graph \(G\)
independently with probability \(q\in(0,1)\), producing \(G_q\). Write \(n=|G|\),
\(\alpha=\alpha(G)\), \(\delta=1-q\), and, for \(y>1\), put
\(A_y=\delta+qy,\ B_y=\delta^2+(1-\delta^2)y\). Then
\[
 \mathbb E\, y^{\alpha(G_q)}
 \le A_y^{\,2\alpha-n} B_y^{\,n-\alpha}
 = (A_y^2/B_y)^{\alpha}(B_y/A_y)^n .
\]
Disjoint unions of edges and isolates attain equality.

*Proof.* Let \(\tau\) denote the minimum vertex-cover size and
\(F(p,s)=\mathbb E_p s^{\tau(G_p)}\), for \(0<p,s\le1\).
The vertex-cover witness lemma gives, in each induced graph \(H\), a vertex set
of size at most \(2\tau(H)\) spanning a graph of cover number \(\tau(H)\).
Deleting a vertex can lower \(\tau\) by at most one and can lower it only inside
the witness. Differentiate the product expectation in each vertex probability,
then set them all to \(p\). This gives
\[
 p\,\partial_p F
 =\mathbb E\!\sum_{v\in H}(s^{\tau(H)}-s^{\tau(H-v)})
 \ \ge\ -2(1-s)\partial_s F .
\]
For \(s=1\) the inequality is read directly. For \(s<1\), each vertex that lowers
the cover number contributes \(-(1-s)s^{\tau(H)-1}\). Along
\(s(t)=1-(1-s)p^2/t^2,\ p\le t\le1\), the differential inequality implies that
\(F(t,s(t))\) is nondecreasing. Therefore
\(F(p,s)\le[1-(1-s)p^2]^{\tau(G)}\).
Weighting the retention law by \(y^{|G_q|}\) multiplies its normalization by \(A_y^n\)
and changes the retention probability to \(p=qy/A_y\).
Use \(s=1/y,\ \alpha(H)=|H|-\tau(H)\), and
\(A_y^2-(1-1/y)(qy)^2=B_y\). This gives the asserted bound. Each isolated vertex
contributes \(A_y\) and each edge contributes \(B_y\). \(\square\)
[Vertex-cover witness and proof](../upper-canonical-deletion/NOTES.md#3-random-deletion) ·
[First-moment differentiation and exact host size, Lemmas 3–4](../upper-deletion-constant/NOTES.md#2-a-sharp-graph-estimate-and-exact-host-size)

## 6. Counting transcripts at their actual widths

For a target factor \(\gamma\), use \(q=(\kappa/\gamma)^2\) and \(M=\lfloor N/q\rfloor\).
Thus \(1/2<q<1,\ N\le M\le2N,\ qM\le N\). Fix the positive tilt \(y>1\) in the table
below. For a chain of three transcripts write \(x_i=(|F_i\cup U_i|-k)/m\)
and let \(x_0=(|C|-k)/m\). We proved \(0\le x_i\le O_i\).
Set \(w_i=c_{+,i}x_{i-1}-c_{-,i}x_i\). By (1), each realised transcript in
this size class has \(|F_i|\le w_i m\).

Add the last \(F_3\) to its terminal graph as isolated vertices. The target \(I\)
is independent in the resulting graph. Its graph independence number is at most
\((1+u+w_3)m\) by (9), and its vertex count is at most \((\kappa+x_3+\xi)m\).
A surviving \(k\)-point target therefore yields at least one graph of surviving
independence number at least \(\kappa m\). Both factors \(A_y^2/B_y\) and \(B_y/A_y\)
are greater than one since \(A_y^2-B_y=q^2y(y-1)\) and \(B_y-A_y=q\delta(y-1)\).

Choose \(\rho_i=f_i/n_i\in(0,1)\) from (5), and put \(l_i=\log(1/\rho_i)\),
\(L_\alpha=\log(A_y^2/B_y)\), \(L_n=\log(B_y/A_y)\).
For a fixed initial container and fixed three output sizes, (2), Lemma 2 and Markov's
inequality bound the normalized log of the union bound by
\[
 \sum_{i=1}^3 [w_i l_i+(\kappa+\xi+x_{i-1})\rho_i]
 +(1+u+w_3)L_\alpha+(\kappa+\xi+x_3)L_n-\kappa\log y .              \tag{10}
\]
This function is affine in the four widths. Its coefficient at \(x_0\) is positive.
For \(i=1,2\) the checker verifies
\(\rho_{i+1}+c_{+,i+1}l_{i+1}>c_{-,i}l_i\). At \(x_2\) there is also the positive
term \(c_{+,3}L_\alpha\). At \(x_3\) the coefficient is positive by the checked
\(L_n>c_{-,3}(l_3+L_\alpha)\).
Hence (10) is largest on the enclosing box at \(x_i=O_i\), where \(w_i=f_i\).
This step accounts for narrow outputs having more possible fingerprints.

There are at most \((M+1)^3\) tuples of output sizes. Lemma 4 of the deletion note
gives \(\Pr\{|\Omega|=N\}\ge1/(M+1)\) for the sampled host \(\Omega\). The consecutive
binomial masses increase up to \(N\) and decrease after it since
\(N<q(M+1)<N+1\). Combining with §1, it is sufficient that
\[
 H_0+\sum_{i=1}^3 f_i(1+l_i)+\frac{4\log(2m^2)}m
 < \kappa\log y-(1+u+f_3)L_\alpha-a L_n .                            \tag{11}
\]
Indeed \(M+1\le2m^2\), and the probability of any surviving \(k\)-point Sidon set
is then strictly smaller than that of exactly \(N\) survivors. Some outcome of
size \(N\) has largest Sidon subset at most \(k-1<\kappa m\le\gamma\sqrt N\).
This proves the claimed strict inequality as soon as (6)–(8) and (11) hold.

## 7. Numerical endpoints and provenance

All decimals and products in this table are exact. Within each row \(P=2D\).

| \(\gamma\) and tilt \(y\) | Pass | \(D\) | \(T\) | \(V\) | \(h\) |
|---|---:|---:|---:|---:|---:|
| \(117/118,\ 1.067\) | 1 | 11,217,000 | \(7355\cdot10^{11}\) | \(4823\cdot10^{19}\) | 23.65 |
| | 2 | 3,272,000 | \(7310\cdot10^{10}\) | \(1633\cdot10^{18}\) | 20.56 |
| | 3 | 147,900 | \(2306\cdot10^8\) | \(3594\cdot10^{14}\) | 24 |
| \(117/118,\ 1.07126\), \(K=35/4\) | 1 | 14,852,000 | \(1288\cdot10^{12}\) | \(1117\cdot10^{20}\) | 24.87 |
| | 2 | 4,254,000 | \(1253\cdot10^{11}\) | \(3691\cdot10^{18}\) | 27.33 |
| | 3 | 69,940 | \(1456\cdot10^8\) | \(3030\cdot10^{14}\) | 78 |
| \(102/103,\ 1.01421\) | 1 | 460,200,000 | \(1227\cdot10^{15}\) | \(3271\cdot10^{24}\) | 43.10 |
| | 2 | 142,400,000 | \(1307\cdot10^{14}\) | \(1200\cdot10^{23}\) | 47.47 |
| | 3 | 3,847,000 | \(1057\cdot10^{11}\) | \(2902\cdot10^{18}\) | 246.36 |

For fixed parameters the cover losses in (6)–(8) decrease with \(m\).
In (11), \(u\) and \(\log(2m^2)/m\) decrease. To check the first fingerprint term
write \(z=\log m,\ b=\log(4m/v)\). Then \(d\log\pi/dz=(1/b-1)/3\), and
\(dH_0/dz=\pi[1-(1-1/b)\log(m/\pi)/3]<0\) throughout the range \(m\ge2^{74}\).
Here \(b>8,\ m/\pi>e^8\), and \(p<1/1000\) at the lower search bracket and
decreases. The remaining entries in (11) are constant. At the simpler powers of two,
the following rational lower bounds on the margins (right minus left) give the scale
of all four checks.

| \(N\) | (6) | (7) | (8) | (11) |
|---:|---:|---:|---:|---:|
| \(2^{164}\) | 0.00555 | 0.0318 | 0.00190 | \(2.59\cdot10^{-6}\) |
| \(2^{166}\), \(K=35/4\) | 0.00205 | 0.0115 | 0.00066 | \(6.2\cdot10^{-7}\) |
| \(2^{196}\) | 0.00514 | 0.0304 | 0.00172 | \(1.50\cdot10^{-7}\) |

For the exact integers in Theorem 1, the script bisects \(N\) and evaluates
\(m=\sqrt{\lfloor N/q\rfloor}\) with directed rational bounds. It proves all four
strict inequalities at the reported integer and proves a strictly positive residual
(left minus right) at its predecessor. At \(N_0-1\) the failing conditions in table
order are (8), (7) and (7). For radicals it brackets the scaled root by
consecutive integers. For logarithms it reduces to \(z\in[1,2]\) and sums the first
128 terms of \(2\sum_{j\ge0}t^{2j+1}/(2j+1)\), \(t=(z-1)/(z+1)\le1/3\).
The remaining tail is at most \(3t^{257}\). The dyadic denominator \(2^{384}\)
is used with outward rounding throughout the series. Monotonicity extends each
endpoint check to every larger \(N\).

**Corollary 3 (size of the covering family).** For any row let
\(m_*=\sqrt{\lfloor N_0/q\rfloor}\). For \(m=\sqrt M\ge m_*\) there is a family
of \(\exp(o(m))\) subsets of \([M]\) of size at most \(am\) covering every Sidon
set of size at least \(\kappa m\). In particular the last two rows retain the
\(K=35/4\) width in this asymptotic sense as well.

*Proof.* Use the three passes with \(j=\lfloor(m/m_*)^{1/4}\rfloor\), multiplying
\(D,P\) by \(j\), \(T\) by \(j^2\), and \(V\) by \(j^3\). At
\((o,x)=(O_{i-1},O_i)\) we have \(o>x\). Before division by \(1-d\), the right
side of (1) is the sum of \((o-x)/D\), \(E_0/T\), and
\([3T(o-x)+Tx+(P+3)E_0]/V\), where \(E_0=(D+P)(o-x)+Dx\).
Each of these nonnegative terms decreases by at least a factor \(j\) under scaling,
and \(d\) decreases weakly. Thus the \(f_i\) used in the cover tests are at most
their tabulated values divided by \(j\). In (4) the terms with \(D/\sqrt m\),
\(D/m\), \(T/m\) and \(V/m\) are all bounded by their values at \(m_*\) because
\(m\ge m_*j^4\). It follows that (6)–(8) still hold.

For a larger target choose the initial fingerprint inside a \(k\)-point subset.
Its one-point extension container contains the full target. Follow the full target
in each pass. Applying the insertion counts to its actual outsiders gives
\(|F|/m\le c_+O_{i-1}<\kappa\), also after scaling. There is a \(k\)-point subset
of that target containing every vertex of \(F\). On this parent it gives the same
transcript, since all yes queries lie in \(F\) and each no query misses the full
target. Hence the pass meets its size bound and still contains the full target.
Finally \(c_+=O(1/j)\). Counting all sets \(F\) with this bound gives normalized
log count \(O((1+\log j)/j)\) per pass by the same binomial estimate as in §1.
The initial cost \(H_0\) tends to zero. \(\square\)

**Where the previous thresholds entered.** The \(R=32\) input to the previous signed
cover already held at \(m\ge10^{14}R^2\). Its fingerprint used
\(p^3=3240000R\log M/m\) and counted \(M^{\lfloor2pm\rfloor+1}\) choices.
Section 1 recertifies the geometric cutoff at \(7/25\), exploits overlap of supports,
allows \(vm\) missed points, and counts the resulting small subsets directly.
The unsigned cover used \(L=\lceil m^{1/8}\rceil\), \(|F|\le32n/L\),
a mass loss budget \(10^{-5}\), an isometry threshold \(18m^{3/4}\), and
\(183m^{15/8}\) discarded incidences. Its single uniform hypothesis \(m\ge2^{240}\)
also paid for ceiling errors, the set-aside pool and the total score error \(0.014\).
Equations (1), (3)–(8) account separately for those requirements. The finite theorem
uses the displayed fixed query thresholds, for which the normalized transcript counts
need only fit the positive rate in (11).

In the previous finite-host step the canonical deletion theorem contributed
\(e_m=52m^{-1/8}+64m^{-1/4}\) and \(P_m/m=96m^{-1/4}\log m\).
The \(R=32\) rows checked \(e_m+z<g\) and \(B_m+P_m/m<z^2-10^{-14}\) at
\(m=2^{240},2^{360}\), respectively, followed by a Chebyshev bound with
host-size slack \(10^{-9}\). Here (9) treats the independent sets in the last
graph, and (10)–(11) pay the exponential tail, all transcript counts, and exact
host size in one inequality. Logarithms are evaluated at the actual integer host.
The deletion-constant note supplies the vertex-cover argument and the binomial
mode. Its doubled-saving theorem treats \(1/100\) and \(1/135\) and requires
\(m\ge2^{256}\) in those rows. The published \(117/118\) and \(102/103\) rows
used canonical deletion as specified in the original unsigned-cover proof.
[Previous finite-host calculation, §5](../upper-new-cover/NOTES.md#5-deletion-and-scope) ·
[Deletion-constant theorem and its range](../upper-deletion-constant/NOTES.md)

Phal and Gemini introduced the one-step fingerprint for the upper bound. Bailleul and Riblet give the compression and Singer-covering argument.
The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. Broader literature and priority
could not be checked offline. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [Park](https://doi.org/10.5281/zenodo.24528338)
