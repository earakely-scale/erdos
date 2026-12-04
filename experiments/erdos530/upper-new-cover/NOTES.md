# An unsigned-distance cover for Erdős #530

Let \(M\) be a positive integer and write \(m=\sqrt M\) and \([M]=\{1,\ldots,M\}\). Sidon means that unordered two-term sums, including doubled points, are unique. In an integer Sidon set each nonzero difference determines its ordered endpoints, since \(a-b=c-d\) implies \(a+d=c+b\). Write \(\ell(N)\) for the minimum, over all \(N\)-element real sets, of their largest Sidon subset size.

**Theorem 1 (cover).** Fix \(\tau\in\{1/100,1/135,1/32\}\). If \(m\ge2^{240}\), there is a family of \(\exp(o(m))\) subsets of \([M]\), each of size at most \((1+\tfrac{35}{4}\tau)m\), covering every Sidon set of size at least \((1-\tau)m\). Here covering means containment of the entire Sidon set in a single member. The family size bounds in §1 are explicit. The previous coefficients at \(1/100\) and \(1/135\) were \(37.5\) and \(35.9\), respectively.

**Theorem 2 (finite hosts).** For every integer \(N\) in the indicated range there is an \(N\)-element subset of \([2N]\) in which every Sidon subset is strictly smaller than the displayed multiple of \(\sqrt N\). In particular each entry bounds \(\ell(N)/\sqrt N\) strictly from above.

| Deficit in Theorem 1 | \(N\ge2^{480}\) | \(N\ge2^{720}\) |
|---|---:|---:|
| \(1/100\) | \(253/254\) | \(220/221\) |
| \(1/135\) | \(346/347\) | \(289/290\) |
| \(1/32\) | \(117/118\) | \(102/103\) |

Both theorems are proved on paper with exact rational computational certificates. The earlier \(427/428\) theorem starts at \(2^{362}\). A different deletion estimate gives \(421/422\) from \(2^{362}\) and \(199/200\) from \(2^{512}\). The \(1/32\) row here uses a smaller container with the original canonical deletion theorem. [Earlier cover](../upper-smaller-k/NOTES.md) · [Refined deletion bounds](../upper-deletion-constant/NOTES.md)

The improvement comes from refining each one-step container to a graph before counting extensions. After the deletions in §2, two surviving pairs of the same **unsigned** length determine a translation or reflection that interchanges the seed and outsider roles. A given outsider has at most one such frequently occurring isometry after a small exceptional set is discarded. This controls both the multiplicity of a length and the possible locations of its second pair. The endpoint estimate below uses both conclusions. The earlier positive-measure obstruction required \(s>11.5\) at one percent. It applied to a counting inequality that charged all pairs of exceptional points. [Earlier cover and endpoint test, Theorems 1–2 and §5](../upper-smaller-k/NOTES.md)

## 1. Preparing a graph

The following constants bound the initial container size, the tested outsider fraction, the isometry threshold and the discarded incidences, respectively.

| \(R=1/\tau\) | \(A_0\) | \(b_*\) | \(h_0\) | \(D_0\) |
|---|---:|---:|---:|---:|
| \(100,135\) | \(2\) | \(1/10\) | \(12\) | \(49\) |
| \(32\) | \(5\) | \(1/3\) | \(18\) | \(183\) |

Each initial cover uses at most \(M^{\lfloor2pm\rfloor+1}\) sets \(C\) of size \(n\le A_0m\) to cover all Sidon sets of size at least \(k=\lceil(1-\tau)m\rceil\), where \(p^3=3240000\log M/(\tau m)\). Use the smaller-k theorem for \(R=100,135\). For \(R=32\) the earlier fixed row has half-interval coefficient 62 and gives \(n\le(1+124/32)m<5m\), with the same fingerprint bound from its §5. The host condition \(m\ge10^{14}R^2\) holds in every row. [Smaller-k theorem](../upper-smaller-k/NOTES.md) · [Fixed \(R=32\) row and fingerprints](../upper-large-deficit/NOTES.md)

Apply the five query rules of the graph refinement to each \(C\), with \(L=\lceil m^{1/8}\rceil\). The original proof uses \(\lceil m^{1/4}\rceil\). For each target \(I\subseteq C\) the rules record vertices in \(F\) and give a graph \(G\) on \(U\subseteq C\setminus F\). We have \(F\subseteq I\subseteq F\cup U\), and \(I\cap U\) is independent. The bounds on insertions and queries in the cited proof use only \(L\ge3\). In particular \(|F|\le32n/L\le32A_0m^{7/8}\). The final degree is below \(L\) by the first stopping rule, so the edge count \(e\) is at most \(nL/2\le(101/200)A_0m^{9/8}\).

Let \(Q_4\) count additive quadruples in \(U\) that contain no graph edge. An additive quadruple is a four-element set with an equal sum of disjoint pairs. At most \(nL^3/4\) are active at termination. Every further edge-free quadruple contains a stored triple. There are at most \(2nL^2/3\) stored triples, each with at most three completions. The resulting count \(Q_4\) is at most \(n(L^3/4+2L^2)\le nL^3\le A_0(101/100)^3m^{11/8}\). [Five query rules, invariants and insertion counts, §1](../upper-canonical-deletion/NOTES.md)

The recorded set alone reproduces the transcript. At each query \(P\), a yes answer records all of \(P\) in \(F\). On a no answer \(P\) contains a vertex outside \(I\), so \(P\not\subseteq F\). Replaying each query with the test \(P\subseteq F\) therefore returns the same graph. Put \(\rho=32/L<1\). The number of possible \(F\)'s is at most \(\rho^{-\rho n}(1+\rho)^n\), by summing \(\binom nj\rho^j\) for \(j\le\rho n\). Its logarithm divided by \(m\) is at most
\[
 \frac{32A_0}{L}(1+\log(L/32))
 \le 32A_0m^{-1/8}(1+\tfrac18\log m-\log32).
\]
The last inequality uses the decrease of \((1+\log(v/32))/v\) for \(v>32\).

Take a target \(I\) with at least \(k\) points. Select \(S\subseteq I\cap U\) with exactly \(k-|F|\) points, which is positive in our range. Thus \(S\) is an independent Sidon seed, \(|S|\le m\), and \(|F|+|S|=k\). The sets output by the cover will be \(F\cup U\). We use the graph and seed to bound their size.

## 2. Equal unsigned distances

**Incidence lemma.** Let \(B_0\subseteq U\setminus S\) with \(b_0=|B_0|\le b_*m\), and put \(J=3b_*(1+b_*)\). Set aside at most \(J^2m/h_0^4\) outsiders. For any subset \(B\) of those remaining, discard at most \(D_0 m^{15/8}\) incidences \((x,a)\in B\times S\). Their remaining distances \(d=|x-a|\) avoid the positive difference set \(D\) of \(S\), and each has multiplicity at most two. For each \(x\in B\) involved in a repeated distance there is a single isometry \(g_x(z)=\pm z+t\) such that the partner of every repeated pair \((x,a)\) is \((g_x(a),g_x(x))\). Thus distinct repeated incidences at a fixed \(x\) have distinct partner outsiders.

*Proof.* Put \(H_0=h_0m^{3/4}\). For \(x\in B_0,\ a\in S\), count representations of \(t=x+a\) and \(t=x-a\) separately, writing \(r(t)\) for either count. In either case
\[
 \sum_t r(t)^2\le b_0|S|+b_0(b_0-1)\le b_*(1+b_*)m^2 .
\]
For \(x\ne y\) the corresponding ordered difference in \(S\) has at most one representation. For each sum with \(r(t)\ge H_0\) put the reflection \(z\mapsto t-z\) on a list. For each such difference put both translations \(z\mapsto z\pm t\) on the list. After deduplicating, this inverse-closed list has at most \(Jm^2/H_0^2\) isometries. The images of \(S\) under two distinct listed isometries intersect in at most two points. For equal signs this follows from uniqueness of a nonzero difference, and for unlike signs from uniqueness of an unordered sum. Set aside every \(x\) in two such images. Summing their intersections over unordered pairs of maps costs at most \(J^2m^4/H_0^4\) vertices. At each remaining vertex there is at most one listed map sending \(x\) into \(S\), by inverse closure. Take any \(B\) of the remaining vertices and write \(b=|B|\). The counts used to form the list still bound completions within \(B\).

Discard incidence pairs that are graph edges. Also discard every pair with \(|x-a|\in D\). To bound the latter charge, choose the unique unordered seed pair realizing that distance. When it contains \(a\), we have \(x=2a-u\) with \(u\in S\). Write \(2\cdot S=\{2a:a\in S\}\). The sum of squares of the representation counts of \((2\cdot S)-S\) is at most \(2m^2\), because fixing two distinct doubled entries prescribes a nonzero difference for the other two entries. Cauchy–Schwarz on \(B\) costs at most \(2m^{3/2}\) incidences. Otherwise there is an additive quadruple with three vertices in \(S\). Each edge-free quadruple accounts for at most 24 ordered choices. Any graph edge in the quadruple joins \(x\) to some \(a_0\in S\). For fixed \(x,a_0\) there are at most two such quadruples, since the other two seed entries have either prescribed sum \(x+a_0\) or prescribed nonzero ordered difference \(x-a_0\). Each quadruple has at most three choices for the compared seed endpoint \(a\).

Consider an ordered comparison of two distinct remaining incidences \((x,a),(y,a')\) of the same distance. If \(x=y\), sum uniqueness gives at most \(2b\) ordered comparisons with \(a+a'=2x\). If \(a=a'\), we have \(x+y=2a\). The representation counts of \((2\cdot S)-B\) have squared sum at most \(|S|b+b(b-1)\), since \(2\cdot S\) has unique nonzero differences. Cauchy–Schwarz on the other endpoint in \(B\) gives at most \(4m^{3/2}\) comparisons.

In the four-distinct case the vertices form an additive quadruple. Count as bad the comparisons on edge-free quadruples (at most 24 per quadruple), and those with graph edge \(xy\) (at most six per edge, since \(a-a'=x-y\) or \(a+a'=x+y\), allowing either order of \(x,y\)). The incidence edges have already been discarded and \(aa'\) is absent. Thus every other comparison has a graph edge \(xa'\) or \(ya\). There is a unique isometry \(g\) taking \(x\) to \(a'\) and \(a\) to \(y\). If it is unlisted, for a fixed edge \(xa'\) the translation gives fewer than \(H_0\) completions with \(y-a=a'-x\) and the reflection gives fewer than \(H_0\) with \(y+a=x+a'\). Using the inverse map handles \(ya\) at the same cost. Thus at most \(4H_0|E(G)|\) further comparisons are bad.

Discard the incidences in bad comparisons, including the coincident-endpoint cases. Badness is symmetric under reversal because the list is inverse-closed. Each discarded incidence therefore occurs as the first incidence in at least one bad ordered comparison. Including the earlier deletions, the number discarded is at most
\[
 e+2m^{3/2}+24Q_4+6e+2b+4m^{3/2}+24Q_4+6e+4H_0 e
 <D_0m^{15/8}.
\]
The last comparison uses §1, \(m\ge2^{240}\), and is checked by the script. Any surviving comparison now uses the unique listed \(g_x\) with \(g_x(x)\in S\). Both entries of its partner are forced. This proves the lemma. \(\square\)

## 3. Charging the second occurrence

Use coordinates \(u_z=R(z-1/2)/M\) on the real line. An isometry of integer coordinates induces an isometry of these coordinates, also denoted by \(g_x\). Write \(\nu=(\tau m)^{-1}\sum_{a\in S}\delta_{u_a}\), whose mass is at least \(R-1-32A_0R m^{-1/8}\). Put \(\varepsilon=1/1250\). If there are at least \(\lceil(s+\varepsilon)\tau m\rceil\) outsiders, take \(B_0\) of that size. This is below \(b_*m\) in each row. By §2 the number of vertices set aside is strictly below \(\varepsilon\tau m\). We can therefore take \(B\) of size \(b=\lceil s\tau m\rceil\) from the remainder. Put \(s'=b/(\tau m)\).

Let \(W\) be the even, nonnegative, decreasing-on-the-positive-axis kernel in §4, with support \([-H,H]\) and integral one. Write \(v(d)=\min(W(d)/2,c)\), \(z(d)=W(d)/2+v(d)\). Let \(0\le\psi\le1\) be the endpoint weight specified there, extended by zero outside \([0,R]\). A singleton incidence of distance \(d\) costs at most \(W\), since \(z\le W\). For a double occurrence, the combined score is \(W+2v\), so charge \(v\) to each incidence. Here weights use the scaled distance \(R d/M\).

For a fixed outsider \(x\), write the extra charge as \(v(1-\psi(u_y))+v\psi(u_y)\), where \(y=g_x(a)\) is its partner's outsider. The first terms sum to at most \(c(b-\sum_{y\in B}\psi(u_y))\), because the partners are distinct. Bound the second terms by allowing all \(a\in S\) with this same \(g_x\). Choose any isometry at an \(x\) without partners. Restoring the discarded incidences costs at most \(D_0 W(0)m^{15/8}\). The weight spent once per distance is at most \(Q=\sum_{d\ge1,\ d\notin D}W(Rd/M)\). The decreasing right-endpoint sum and Sidon uniqueness give
\[
 2Q/(\tau^2M)\le R-\mathcal E_W(\nu)+|S|W(0)/(\tau^2M),
 \qquad \mathcal E_W(\nu)=\iint W(y-y')\,d\nu(y)d\nu(y').
\]
Indeed each represented distance is subtracted once, with two orders in the energy and the diagonal accounted for separately.

Combining these estimates, the average over \(t=u_x\), \(x\in B\), of
\[
 \mathcal E_W(\nu)+2s\int [z(y-t)-v(y-t)\psi(g_x(y))]\,d\nu(y)
              +2cs^2\psi(t)                                           \tag{1}
\]
is at most \(R+2cs^2+14/1000\) in the range checked below. Before replacing \(s'\) by \(s\), the right side is \(R+2c(s')^2+
R^2W(0)(m^{-1}+2D_0m^{-1/8})\). The integrand in brackets and the endpoint bonus are nonnegative, and \(0\le s'-s\le R/m\). This gives the claimed replacement with the explicit error in the checker.

## 4. A grid certificate for every seed, position and isometry

All three rows use \(s=9749/1000\), \(q=24\), \(H=7\), \(\beta=8/25\), and \(c=13/1000\). At coordinates \(j/2\) for \(0\le j\le9\), give the left endpoint profile height \(h_j/1000\), where
\[
 (h_0,\ldots,h_9)=(1000,825,665,515,390,275,175,85,5,0).
\]
Interpolate linearly and set the profile to zero past \(9/2\). On \([0,R]\), \(\psi\) is the sum of this profile and its reflection about \(R/2\). The two supports are disjoint.

The broad tent in \(W\) has width \(H\) and area \(1-\beta\). The other tent has width \(1/q\) and area \(\beta\). A tent of width \(h\) and unit height here is \((1-|y|/h)_+\). On nodes \(j/q\), \(0\le j\le Rq\), put \(G_{jk}=W((j-k)/q)\). Then \(G\succeq\beta q\,\mathrm{Id}\). The narrow tent gives precisely this diagonal and the broad tent is positive semidefinite because its values are proportional to the overlaps of intervals of length \(H\).

Use a single uniform \(V\in[0,1)\) and round every coordinate \(y\) to node index \(\lfloor qy+V\rfloor\), including the center \(t\). For two coordinates the difference of their rounded indices takes the floor and ceiling of their scaled difference with the linear interpolation probabilities. This follows by considering the fractional part of the smaller coordinate plus \(V\). Thus expected grid energy equals the original energy. The expectation of the interpolated grid score \(z\) is at most its true value because on each grid interval \(W\) is affine and \(z=\min(W,W/2+c)\) is concave in \(W\). The expectation of the grid value of \(\psi(t)\) equals its exact value by linear interpolation. All rounded seed masses are nonnegative and their total is unchanged.

We upper-bound the subtracted term for each outcome of the rounding. If \(i,j\) are the rounded indices of \(t,y\), the scaled distances differ by less than one grid spacing, giving the upper ordinate
\[
 V_{ij}=\min(c,W(\max(0,|j-i|-1)/q)/2).
\]
On \(|y-t|\le H\) at most one of the two endpoint pieces of \(\psi(g_x(y))\) is present, because the gap between their supports exceeds \(2H\). It is a translate or reflection of the nonincreasing left endpoint profile, supported to one side of its peak. When the peak is at real coordinate \(a\) and the piece extends to the right, put \(r=j-\lfloor qa\rfloor\). Nonzero weight requires \(r\ge0\), since \(y\ge a\). Also \(q(y-a)\ge r-2\). Therefore an upper envelope is the value at node \(\max(0,r-2)\) of the left profile for \(r\ge0\), and zero for \(r<0\). For a leftward piece use \(r=\lceil qa\rceil-j\), with the same bounds. Thus the subtracted ordinate is at most \(h_j=V_{ij}e_{\pm(j-k)}\) for a translate of one of the two oriented grid envelopes \(e\), with zero extension.

For arbitrary rational grid charges \(a_j\), put \(Z_j=s z((j-i)/q)\) and \(l=\min_j(Z_j+(Ga)_j)\). Let \(u\) be the rounded seed mass vector, of mass at least \(A=R-1-10^{-5}\). When \(l>0\), expanding at \(a\) gives
\[
 u^TGu+2(Z-sh)^Tu \ge
 2Al-a^TGa-2s h^Ta-\frac{s^2\sum_j h_j^2}{\beta q}.
\]
Indeed the remaining quadratic is at least \(\beta q\|u-a\|_2^2-2s h^T(u-a)\), which bounds its loss by completing the square. To cover all translations and both orientations the checker takes the largest correlation of \(a_j^+V_{ij}\) with the envelope. It uses \(\sum_j h_j^2\le c^2\sum_r e_r^2\). The resulting lower bound plus \(2cs^2\psi(i/q)\) strictly exceeds \(R+2cs^2+14/1000\) at every node. Reflection reduces the check to half the nodes. Taking expectation proves the same strict lower bound for (1), contradicting §3. In particular \(|U\setminus S|<(s+\varepsilon)\tau m\), so
\[
 |F\cup U|< k+(s+\varepsilon)\tau m\le (1+(s+\varepsilon-1)\tau)m+1 .
\]
Since \(s+\varepsilon-1+R/m<35/4\), retain only transcripts whose output meets the theorem's size bound. Every large target follows one of them. The two transcript counts in §1 multiply, and their combined logarithm is \(o(m)\) at each fixed deficit.

From the repository root run

    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-new-cover/check.py

The checker requires Python 3.10 or later, NumPy and SciPy. The linear solver proposes charges. After rounding them to multiples of \(2^{-32}\), the program checks the potential, energy, worst translated envelope, rounding errors and final inequalities with integers and rational numbers. The least certified margin after all finite error allowances exceeds \(5/1000\) for \(R=100,135\) and \(4/1000\) for \(R=32\). It occurs at node 12 in each row, among 1,201, 1,621 and 385 centers, respectively. Small direct checks also exercise the grid multiplication, common rounding, and translation and reflection partners.

## 5. Deletion and scope

Put \(K=35/4\) and \(\eta=10^{-9}\). Use the following positive margins and tail parameters.

| \(R\) | Range of \(N\) | Lower bound \(m_0\) | Margin \(g\) | Tail \(z_0\) |
|---|---|---:|---:|---:|
| \(100,135\) | \(N\ge2^{480}\) | \(2^{240}\) | \(106/100000\) | \(1055/10^6\) |
| \(100,135\) | \(N\ge2^{720}\) | \(2^{360}\) | \(74/10^7\) | \(73/10^7\) |
| \(32\) | \(N\ge2^{480}\) | \(2^{240}\) | \(17/10000\) | \(167/100000\) |
| \(32\) | \(N\ge2^{720}\) | \(2^{360}\) | \(13/10^6\) | \(12/10^6\) |

Choose \(\delta=(\tau+g)/(1-K\tau)\), \(u=1-\delta-\eta\), \(M=\lfloor N/u\rfloor\), and \(m=\sqrt M\). Then \(0<\delta<1/2<u<1\), \(N\le M\le2N\), and \(m\ge m_0\). Delete each integer independently with probability \(\delta\). For each output \(C\) of Theorem 1, the deletion theorem bounds the probability that the maximum surviving Sidon size is at least
\[
 (1-2\delta)m+\delta|C|+(e_m+z_0)m
\]
by \(\exp(P_m-z_0^2m)\), where \(e_m=52m^{-1/8}+64m^{-1/4}\) and \(P_m=96m^{3/4}\log m\). Its hypotheses hold because \(|C|\le(1+K\tau)m<2m\). The first two terms in this threshold total at most \((1-\tau-g)m\). [Deletion theorem (1) and §4](../upper-canonical-deletion/NOTES.md)

The normalized logarithm of our family size is bounded by
\[
 B_m=2(3240000R)^{1/3}(2\log m)^{4/3}m^{-1/3}
       +2(\log m)/m
       +32A_0m^{-1/8}(1+\tfrac18\log m-\log32).
\]
The first two terms count the initial containers and the third counts the recorded sets of §1. In both ranges the checker verifies \(e_m+z_0<g\) and \(B_m+P_m/m<z_0^2-10^{-14}\). It suffices to bound the expressions at \(m_0=2^P\). A term \(m^{-a}(\log m)^d\) decreases when \(\log m>d/a\), and the last term in \(B_m\) decreases when \(m^{1/8}>32\). These conditions hold throughout since \(\log 2=\int_1^2 dt/t\ge1/2\). Use \(\log2<7/10\) from the cubic Taylor lower bound for \(\exp(7/10)\), \((3240000R)^{1/3}<1000\), and \((2\log m_0)^{4/3}<10000\). For the last term use \(32 A_0(1+(P/8-5)(7/10))2^{-P/8}\). This leaves only rational comparisons.

The union bound now costs at most \(\exp(-10^{-14}m)<1/4\) for a surviving Sidon set of size \(k\). The number of survivors has mean \((1-\delta)M>N+\eta N-1\) by the floor bound and \(u<1\), and variance at most \(\delta M\le N\). As \(\eta N\ge2\), Chebyshev costs at most \(4/(\eta^2N)<1/4\) for fewer than \(N\) survivors. Trim a successful outcome to \(N\) points. Its largest Sidon subset has size at most \(k-1<(1-\tau)m\). For each denominator \(d\) in Theorem 2 the checker verifies \((1-\tau)^2<(1-1/d)^2u\). Since \(uM\le N\), this proves the claimed strict finite bounds. \(\square\)

**Corollary (limiting coefficient).** The \(1/32\) row gives
\[
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}
       \le \frac{31}{32}\sqrt{\frac{93}{89}} .
\]
Indeed for any sufficiently small fixed \(g,\eta>0\) take \(z_0=g/2\). The three terms in \(B_m\), as well as \(e_m\) and \(P_m/m\), tend to zero. The same deletion and trimming proof gives a limiting upper bound \((1-\tau)/\sqrt{1-\delta-\eta}\). Now let \(g,\eta\) tend to zero. At \(K=35/4\) and \(\tau=1/32\), \(\delta\) tends to \(4/93\). \(\square\)

Phal and Gemini's fingerprint supplies the first stage, in the quantitative form of the previous row certificates. The unrestricted-cover obstruction from lifted Singer sections still gives \(K\ge1/(1-\tau)\). Bailleul and Riblet give the cyclic Singer covering used there. The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. Broader literature and priority were unavailable offline. [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Lifted sections, §6](../upper-large-deficit/NOTES.md) · [Bailleul and Riblet, §2.1](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
