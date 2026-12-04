# Smaller one-step containers for Erdős #530

Write \([M]=\{1,\ldots,M\}\) and \(m=\sqrt M\). A Sidon set has
distinct unordered two-term sums, including repeated summands. Put
\(C_1(T)=\{x\in[M]:T\cup\{x\}\ \text{is Sidon}\}\).
The function \(\ell(N)\) is the minimum, over \(N\)-element real sets,
of the largest cardinality of a Sidon subset.

**Theorem 1 (one-step cover).** For either row below put \(\tau=1/R\),
assume \(m\ge10^{14}\tau^{-2}\), and set \(p^3=3240000\log M/(\tau m)\).
There is a family of at most \(M^{\lfloor 2pm\rfloor+1}\) sets \(C_1(T)\),
each of size at most \((1+K\tau)m\), that covers every Sidon set of size
at least \((1-\tau)m\). Its fingerprint \(T\) can be taken inside the
set it covers.

| Deficit \(\tau\) | Exceptional-set coefficient \(s\) | Covering coefficient \(K\) |
|---|---:|---:|
| \(1/100\) | \(38.49\) | \(37.5\) |
| \(1/135\) | \(36.89\) | \(35.9\) |

At a smaller deficit \(0<\tau'\le1/R\), the same row gives coefficient
\(K/(R\tau')\) because every seed meeting the smaller deficit meets
the row's threshold and \(m\ge10^{14}(\tau')^{-2}\) suffices.

**Theorem 2 (finite consequence).** For every integer \(N\ge2^{362}\)
there is an \(N\)-element set \(A\subseteq[2N]\) in which every Sidon
subset has fewer than \((427/428)\sqrt N\) points. In particular
\(\ell(N)<(427/428)\sqrt N\). The one-percent row alone gives
\(\ell(N)<(510/511)\sqrt N\) on the same range. The earlier paper
obtained \((1199/1200)\sqrt N\) with a covering coefficient of 96.
[Previous finite bound, Theorem 1.1](../paper/gap.pdf)

The earlier one-percent row allowed \(48\tau m\) exceptional points in
each half of the interval, giving \(96\tau m\) in total. A random cut
here gives one count for the whole interval. We keep the seed's exact
weighted difference count until the location \(x\) being tested is
known. A rational calculation bounds the resulting quadratic form
together with the local count at \(x\), giving \(38.49\tau m\)
exceptions in total. The original seed contributes at most
\((1-\tau)m+1\) further points. These are paper proofs with
computational certificates.
[Earlier covering and its verification](../upper-large-deficit/VERIFY.md) ·
[Deletion theorem](../upper-canonical-deletion/NOTES.md) ·
[Certificate program](check.py)

An earlier argument at very small deficits used sum uniqueness across
a separating block. The coin in §1 allows witnesses to cross the cut
at one-percent deficit. The endpoint test and the second-fingerprint
observation in §5 were suggested by cx-brisk-tern in entry 6881 of
the task thread. [Separating-block argument, §3](../upper-best/NOTE.md)

## 1. A count using both ends of the interval

Take a Sidon seed \(S\) of size \(k=\lceil(1-\tau)m\rceil\). The host
assumption gives \(k\le m\). Place integer \(a\) at
\(u_a=R(a-1/2)/M\in[0,R]\), so reflection acts by \(u\mapsto R-u\).
A nonzero signed difference determines its ordered pair in \(S\), since
\(a-b=a'-b'\) implies \(a+b'=a'+b\). Write \(D\) for the positive
differences of \(S\). For \(x\notin S\) let \(R_S(x)\) count ordered
triples \(a+b-c=x\) in \(S^3\). Put \(r=10^{-4}\) and
\(E=\{x\in[M]\setminus S:R_S(x)<r\tau m\}\).

Use nonnegative weights \(w_+,w_-\) on nonnegative displacements,
specified in §3. Define
\[
 W(v)=w_+(|v|)+w_-(|v|),\qquad
 g(w)=\min_{j\ge1,\ j\in\mathbb Z}(j-1+w/j),\qquad
 Q=\sum_{d\ge1,\ d\notin D}W(Rd/M).
\]
Let \(g_*=\max_{\pm,v}g(w_\pm(v))\). For every integer \(f\ge0\),
\(g(w)f\le f(f-1)+w\). For \(f>0\) take \(j=f\), and for \(f=0\)
use \(w\ge0\).

Choose a cut uniformly on \([b,R-b]\), with distribution function \(C\).
Points to its left have orientation \(+1\), points to its right
orientation \(-1\). Assign ties to the right. Independently choose
one of the two sides by a fair coin. A point \(x\) on the chosen side
may use all witnesses \(a\in S\). A point on the other side may use
the witnesses on its own side. Give an allowed witness the score
\(g(w_{\operatorname{sign}(d)}(R|d|/M))\), where
\(d=\epsilon_x(a-x)\) and \(\epsilon_x\) is the orientation of \(x\).
Write \(F_x\) for the expected sum of the scores at \(x\).

**Counting lemma.** For every \(B\subseteq E\),
\[
 \sum_{x\in B}(F_x-rg_*\tau m)\le |B|(|B|-1)+Q.                 \tag{1}
\]

*Proof.* Fix the cut and coin. For each nonzero signed displacement
\(d\), let \(f(d)\) count allowed pairs \((x,a)\), \(x\in B\), with
\(a=x+\epsilon_xd\). At a given \(x\), each pair with \(|d|\in D\)
yields a distinct triple counted by \(R_S(x)\). Indeed,
\(a-x=u-v\) with \(u,v\in S\) gives \(a+v-u=x\), and the first
entry identifies the displacement. The inequality for \(g\) on the
remaining displacements spends \(Q\) once and leaves at most
\(\sum_d f(d)(f(d)-1)\) to count.

For distinct ordered \(x,x'\) of the same orientation, a common
displacement requires \(a-a'=x-x'\), giving at most one. For opposite
orientations it requires \(a+a'=x+x'\). There is at most one unordered
pair in \(S\) of that sum. In either coin outcome, the witness assigned
to the side restricted by the coin must lie on that side. Thus the
number of assignments is at most the number of distinct members of the
unordered pair on the restricted side. The two outcomes restrict
complementary sides, so their counts sum to at most two, including
when the summands coincide. Each assignment gives at most one signed
displacement. The expected charge per ordered pair is at most one.
Sum over the pairs and average over the cut. \(\square\)

Write \(t=u_x\) and \(g_\pm(v)=g(w_\pm(v))\). The expected score for
a seed point at \(y\) is \(Z_t(y)\), with \(v=|y-t|\), where
\[
\begin{aligned}
 y>t:\quad Z_t(y)&=[1-(C(t)+C(y))/2]g_+(v)+C(t)g_-(v),\\
 y<t:\quad Z_t(y)&=[(C(t)+C(y))/2]g_+(v)+(1-C(t))g_-(v).
\end{aligned}                                                     \tag{2}
\]
For example, if \(y>t\), cuts above \(y\) give the forward score with
probability one. Cuts between \(t\) and \(y\) give it with probability
\(1/2\). Cuts below \(t\) give the reverse score. Equality \(y=t\)
never occurs in the seed for \(x\in E\).

## 2. The quadratic inequality

Let \(\nu=(\tau m)^{-1}\sum_{a\in S}\delta_{u_a}\), of mass at least
\(R-1\). For any finite signed measure \(\xi\) write
\(\mathcal E_W(\xi)=\iint W(y-z)\,d\xi(y)d\xi(z)\), and put
\(L=\int_{\mathbb R} W\). Our \(W\) is a positive sum of even tents
and is nonincreasing on the positive half-line. A right rectangle sum
gives \(\sum_{d\ge1}W(Rd/M)\le(M/R)L/2\). Each actual positive
difference occurs exactly once. Accounting for both orders and the
\(k\) diagonal terms gives
\[
 \frac{2Q}{\tau^2M}\le RL-\mathcal E_W(\nu)+\frac{kW(0)}{\tau^2M}
 \le RL-\mathcal E_W(\nu)+W(0)/10^{14}.                         \tag{3}
\]
Also \(F_x/(\tau m)=\int Z_t\,d\nu\).

We certify for every \(x\in E\) that
\[
 2s\int Z_t\,d\nu+\mathcal E_W(\nu)>
      RL+ W(0)/10^{14}+2s(s+rg_*).                              \tag{4}
\]
Together (3) and (4) imply
\(F_x-rg_*\tau m>s\tau m+Q/(s\tau m)\).
If \(|E|\ge s\tau m\), sample \(B\) by retaining each point of \(E\)
independently with probability \(s\tau m/|E|\). Then
\(\mathbb E|B|=s\tau m\) and \(\mathbb E[|B|(|B|-1)]\le(s\tau m)^2\).
The expectation in (1) contradicts this strict pointwise estimate.
Consequently \(|E|<s\tau m\).

## 3. A certificate for all locations

Read the two lists of heights in order of decreasing widths
\(\lambda=48,24,12,6,3,3/2,1/2\). All decimals are exact.

| \(R\) | \(b\) | \(q\) | \(\beta\) | Forward heights | Reverse heights |
|---:|---:|---:|---:|---|---|
| 100 | 15 | 30 | 326 | 0.75, 9.5, 11.75, 29, 32.5, 36.25, 8 | 0, 0, 4, 2.75, 7.5, 22.5, 4.25 |
| 135 | 19 | 28 | 298 | 1.34, 6.71, 12.7, 23.37, 29.61, 31.75, 7.09 | 0, 0.02, 3.48, 1.69, 7.19, 24.2, 3.76 |

For each listed width \(\lambda\) add the tent \(c_\pm(1-v/\lambda)_+\)
to \(w_\pm\). The final tent has width \(h=1/q\), total height \(\beta q\),
and forward and reverse shares \(13/25\) and \(12/25\). Thus
\(L=\sum_\lambda(c_++c_-)\lambda+\beta\), with the sum over the listed
widths. All widths are multiples of \(h\).

Every even tent is positive semidefinite on finite signed measures.
For a unit-height tent of width \(\lambda\), its energy is
\(\lambda^{-1}\int_{\mathbb R}\xi([a,a+\lambda])^2\,da\), by measuring
the window starts containing two points. For any signed grid measure
\(\eta\), expanding \(\mathcal E_W(\nu-\eta)\ge0\) gives
\[
 2s\int Z_t\,d\nu+\mathcal E_W(\nu)
 \ge 2\int(sZ_t+W*\eta)\,d\nu-\mathcal E_W(\eta).               \tag{5}
\]
The charges of \(\eta\) may depend on \(t\). They need only give a lower
bound for the potential at every seed location.

By reflection it suffices to take \(0\le t\le R/2\). Put \(i=\lceil t/h\rceil\)
and translate all locations by \(ih-t\). The center is now the grid
node \(ih\), and the host lies in \([0,R+h]\). Work on nodes \(jh\),
\(0\le j\le Rq+1\). The cut probabilities still use the original
locations. On either cell adjacent to \(jh\) the original witness
coordinate belongs to \([(j-2)h,(j+1)h]\), and \(t\in[(i-1)h,ih]\).
For the \(y>t\) line of (2) the coefficient lower bounds at node \(j\) are
\[
 1-[C(ih)+C((j+1)h)]/2,\qquad C((i-1)h).
\]
For the \(y<t\) line they are
\[
 [C((i-1)h)+C((j-2)h)]/2,\qquad 1-C(ih).
\]
Apply these to the two scores at distance \(|i-j|h\) and multiply by
\(s\). Use the appropriate line for \(j>i\) or \(j<i\) and the smaller
of both at \(j=i\). The program rounds the scaled scores and the
resulting ordinate down.

Linear interpolation of the ordinates minorizes \(sZ_t\) on each cell.
Indeed \(w_\pm\) are affine there as functions of distance from the
center. Their composition with \(g\), a minimum of affine functions,
lies above its chord. Each true nonnegative coefficient from (2)
exceeds or equals its bound at both endpoints of the cell.
Multiplying the chord bound and summing proves the claim, also for
cells adjacent to \(ih\).

Write \(z_j\) for the resulting lower ordinate and \(G_{jk}=W((j-k)h)\).
For rational charges \(a_j\) at the nodes, \(W*\eta\) is linear on
every cell. It suffices to check
\[
 c=\min_j\{z_j+(Ga)_j\}>0,\qquad
 2(R-1)c-a^\mathsf{T}Ga-RL-W(0)/10^{14}>2s(s+rg_*).             \tag{6}
\]
Indeed (5) and the mass lower bound give (4) throughout the host.
All arithmetic in (6) is integral or rational. The floating point
solve proposes charges, which are rounded to multiples of \(2^{-20}\)
before computing either side. The inequality holds for any charges
that pass the test. The active integer for \(g(w)\) satisfies
\(j(j-1)\le w\le j(j+1)\), from the intersection of consecutive lines.

The checker uses Python 3.10 or later, NumPy and SciPy. From the
repository root, run

    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-smaller-k/check.py

For \(R=100\) all 1,501 center cells pass. The least surplus in (6),
divided by \(2s\), is at least \(87/1000\), at cell 820. For \(R=135\)
all 1,891 cells pass, with least surplus at least \(175/1000\), at cell
0. The program also checks both coin outcomes on 50,820 finite
seed/cut/point-pair cases and compares its tent recurrence with direct
matrix multiplication on a signed vector.

## 4. Fingerprints and random deletion

For \(x\notin S\cup E\), the supports of its ordered triples contain
a family of at least \(r\tau m/162\) disjoint sets of size two or
three. Indeed a support accounts for at most \(3^3=27\) ordered
triples. A vertex occurs in at most two supports, since the negative
role fixes a positive unordered pair by its sum, and a positive role
fixes an ordered pair by its nonzero difference. Each support in a
maximal disjoint family therefore accounts for at most six supports.
Containing any such support excludes \(x\) from \(C_1(T)\).

When \(p<1\), independently sample the seed with probability \(p\).
The probability of missing all disjoint supports at \(x\) is at most
\(\exp(-p^3r\tau m/162)=M^{-2}\). A union bound over \(x\) costs at
most \(M^{-1}\), and Markov's inequality costs at most \(1/2\)
for a fingerprint of size exceeding \(2pm\). When \(p\ge1\) take
\(T=S\). Some \(T\) of the stated size thus satisfies
\(S\subseteq C_1(T)\subseteq S\cup E\). Keeping the seed size gives
\[
 |C_1(T)|<(1-\tau)m+1+s\tau m.
\]
The coefficient is at most \(s-1+1/(\tau m)\), with
\(1/(\tau m)\le \tau/10^{14}\). Count all fingerprints of size at most
\(\lfloor2pm\rfloor\) by \(M^{\lfloor2pm\rfloor+1}\), retaining
containers satisfying the size bound. A larger Sidon set contains
a \(k\)-element seed, and every point of the larger set extends
its fingerprint. This proves Theorem 1. In particular the logarithm
of the family size is \(O(\tau^{-1/3}M^{1/3}(\log M)^{4/3})\),
which is \(o(m)\) at either fixed deficit. The constants 27 and 6
affect the number of fingerprints through \(p\). The covering
coefficient follows from the number of exceptional points.
[Phal and Gemini, Lemma 4.4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

To prove Theorem 2, use either row of Theorem 1 with
\(\sigma=1/R\). Let \(g_0=3/100000\), \(\eta=10^{-8}\), and put
\[
 \delta=\frac{\sigma+g_0}{1-K\sigma},\quad
 u=1-\delta-\eta,\quad M=\lfloor N/u\rfloor,\quad m=\sqrt M.
\]
Here \(1/2<u<1\), \(0<\delta<1/2\), \(N\le M\le2N\), and
\(\delta-\sigma-K\sigma\delta=g_0\). Delete each integer in
\([M]\) independently with probability \(\delta\).

The deletion theorem for a fixed container \(C\) of size at most \(2m\)
bounds the probability that its surviving Sidon maximum is at least
\((1-2\delta)m+\delta|C|+(e_m+z)m\) by
\(\exp(P_m-z^2m)\), where
\[
 e_m=52m^{-1/8}+64m^{-1/4},\qquad P_m=96m^{3/4}\log m .
\]
The cover bound gives \((1-2\delta)m+\delta|C|\le(1-\sigma-g_0)m\).
The normalized log of the number of containers is at most
\[
 B_m=2(3240000/\sigma)^{1/3}(2\log m)^{4/3}m^{-1/3}
       + (2\log m)/m .
\]
These are the tail and fingerprint count from the previous proof.
[Deletion theorem (1) and §4](../upper-canonical-deletion/NOTES.md)

Set \(z=1/50000\). For \(m\ge m_0=2^{181}\), both rows satisfy
\[
 e_m+z<g_0,\qquad B_m+P_m/m<z^2-10^{-11}.
\]
For the first comparison use \((3/2)^8<2^5\) to get
\(e_m\le104/(3\cdot2^{22})+64/2^{45}\).
For the second it suffices to evaluate the upper bounds at \(m_0\).
Each term \(m^{-a}(\log m)^d\) with \(a>0,d\ge0\) decreases for
\(\log m>d/a\), by differentiation. Here \(d/a\le4\) and
\(\log m_0>4\) (for example \(\log 2=\int_1^2 dt/t\ge1/2\)).
At \(m_0\), use \(\log 2<7/10\), \(2\log m_0<256\),
\((3240000/\sigma)^{1/3}<2^{11}\), \(256^{4/3}<2^{11}\), and
\((19/16)^4<2\). This gives
\[
 B_m+P_m/m
 \le 2^{-37}+256\,2^{-181}
     +96\cdot181\cdot(7/10)\cdot16/(19\cdot2^{45}).
\]
The certificate checks both strict rational comparisons. The cubic
Taylor sum for \(\exp(7/10)\) exceeds 2, justifying the log upper bound.
Also \(m_0\sigma^2\ge10^{14}\) and \(1+K\sigma<2\) in both rows.

The union bound now gives probability at most \(\exp(-10^{-11}m)<1/4\)
of a surviving Sidon set of size \(\lceil(1-\sigma)m\rceil\).
The expected number of survivors exceeds \(N+\eta N-1\), since
\((1-\delta)M>(1-\delta)(N/u-1)\). Its variance is at most
\(\delta M\le N\). As \(\eta N\ge2\), Chebyshev gives probability
at most \(4/(\eta^2N)<1/4\) of fewer than \(N\) survivors. There is
an outcome with at least \(N\) survivors and no Sidon set reaching
the threshold.

| \(R\) | \(\delta\) | Saving \(c\) | Exact final comparison |
|---:|---:|---:|---|
| 100 | \(1003/62500\) | \(1/511\) | \((99/100)^2<(510/511)^2(98395199/100000000)\) |
| 135 | \(20081/1982000\) | \(1/428\) | \((134/135)^2<(427/428)^2(98095949009/99100000000)\) |

In each row the last factor is \(u\). Trim to any \(N\) survivors.
Their largest Sidon subset has size at most
\(\lceil(1-\sigma)m\rceil-1<(1-\sigma)m<(1-c)\sqrt N\), since
\(uM\le N\). This proves Theorem 2.

## 5. An obstruction in the endpoint estimate

**Proposition.** At \(\tau=1/100\), a proof of (4) using the relaxation
to arbitrary positive measures of mass \(R-1\) must have \(s>23/2\).
The same necessity holds for the half-size parameter in the earlier
separate-half certificate.

*Proof.* Test the relaxed inequality at \(t=0\) on the measure
\(\kappa\,du\) on \([0,R]\), where \(\kappa=1-1/R\). For any of the
nonnegative kernels supported on \([0,R]\) as above,
\(\mathcal E_W(\kappa\,du)=2\kappa^2\int_0^R(R-u)W(u)\,du\).
At the endpoint \(Z_0(u)\le g(w_+(u))\). Dropping the positive finite
errors and the costs of \(w_-\) gives the necessary inequality
\[
 \kappa\int_0^R[g(w_+(u))-p(u)w_+(u)]\,du>s,\qquad
 p(u)=q_0+\kappa u/s,\quad q_0=R(1-\kappa^2)/(\kappa s)=199/(99s).
\]
For the earlier test, drop the variance and error costs in its (7) and
use \(C_1=2\int W\) and \(C_2\ge\int u W\) on the positive half-line.
The same necessary inequality follows. The mass \(\kappa\) occurs for
integer \(m\) divisible by 100.
[Earlier endpoint inequality, §§2–4](../upper-large-deficit/NOTES.md)

For \(p>0\),
\(\sup_{v\ge0}(g(v)-pv)=2\sum_{j\ge1}(1-jp)_+\).
Indeed \(g(0)=0\) and \(g\) has slope \(1/j\) on the successive
intervals \([j(j-1),j(j+1)]\) of length \(2j\). Add its positive
excess slopes over \(p\). Integrating the supremum to infinity and
changing variables to \(p=q_0+\kappa u/s\) gives
\[
 H(q_0)=\sum_{j\ge1}(1-jq_0)_+^2/j>1.
\]
At \(s=23/2\), the exact sum is \(34347097/34564860<1\).
It decreases as \(s\) decreases. In fact the crossing is in
\(1/6<q_0<1/5\), where \(H(q_0)=137/60-10q_0+15q_0^2\).
Solving \(H(q_0)=1\) gives the sharper necessary inequality
\(s>5970/[99(10-\sqrt{23})]\). \(\square\)

Even crediting the full seed deficit, this proof spends \(s-1>10.5\)
on the limiting covering coefficient. The earlier split spends \(2s\)
on the two exceptional sets. This obstruction concerns the proof
inequality. For actual subexponential covers at one percent, the
lifted Singer sections give the lower bound \(K\ge100/99\), leaving
room for \(K=10\).
[Lifted sections, §6](../upper-large-deficit/NOTES.md) ·
[Bailleul and Riblet, §2.1](https://arxiv.org/abs/2605.03181)

One way past the endpoint estimate would use how exceptions interact
with a chosen fingerprint. For \(T\subseteq S\) and
\(x\in C_1(T)\setminus S\), let \(d_T(x)\) count the \(y\in S\) for
which \(T\cup\{x,y\}\) fails to be Sidon. If all but \(b_0\) of these
outsiders have \(d_T(x)\ge d>0\), sampling
\(\lceil k\log(2M)/d\rceil\) points of \(S\) with replacement misses
such a point's witnesses with probability at most \(1/(2M)\).
A union bound gives a set of sampled points \(U\) with
\(|C_1(T\cup U)|\le k+b_0\). A bound \(k+b_0\le(1+10\tau)m\) with
\(d/(\log M)^2\to\infty\) at fixed \(\tau\) would give the desired
size with subexponentially many fingerprints, starting from the
fingerprints of Theorem 1. The required degree estimate for arbitrary
near-extremal seeds remains open.

The offline comparison covered Phal–Gemini's one-step construction and the Singer covering in Bailleul–Riblet.
The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. Broader literature and priority were unavailable
offline. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Bailleul and Riblet](https://arxiv.org/abs/2605.03181) ·
[Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
