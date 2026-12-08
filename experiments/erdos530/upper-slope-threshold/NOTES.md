# Finite thresholds for the endpoint-weighted Erdős #530 bound

Let \(\ell(N)\) be the minimum, over \(N\)-element sets of reals, of the largest size of a Sidon subset. Sidon means uniqueness of unordered two-term sums, including doubles. All logarithms are natural unless a base is shown. Write \([M]=\{1,\ldots,M\}\), \(m=\sqrt M\), and
\[
 \beta=243/1000,\qquad \rho=1/160,\qquad
 \delta=(\beta-\rho^2)/2=31099/256000,\qquad q=1-\delta=224901/256000.
\]

**Theorem 1.** In each row, every integer \(N\ge N_0\) admits an \(N\)-element subset of \([2N]\) whose Sidon subsets have size strictly less than \(c\sqrt N\). In particular \(\ell(N)<c\sqrt N\).

| \(c\) (exact) | \(N_0\) | First level \(L_1\) | Final level \(L\) |
|---:|---:|---:|---:|
| \(47/50=0.94\) | \(\lceil q\,2^{242}\rceil\) | \(25\cdot2^{28}\) | \(33\cdot2^{15}\) |
| \(15/16=0.9375\) | \(\lceil q\,2^{316}\rceil\) | \(7\cdot2^{41}\) | \(3\cdot2^{26}\) |
| \(937378481/10^9\) | \(2^{342}\) | \(55\cdot2^{42}\) | \(37\cdot2^{25}\) |
| \(0.9373\) | \(\lceil q\,2^{420}\rceil\) | \(35\cdot2^{55}\) | \(17\cdot2^{34}\) |
| \(0.93729373\) | \(\lceil q\,2^{650}\rceil\) | \(25\cdot2^{92}\) | \(19\cdot2^{57}\) |
| \(0.937293727307516\) | \(\lceil q\,2^{1024}\rceil\) | \(25\cdot2^{153}\) | \(13\cdot2^{95}\) |
| \(0.937293727307507377\) | \(\lceil q\,2^{1536}\rceil\) | \(2^{245}\) | \(2^{150}\) |

The former cutoffs were \(2^{448}\) for \(0.94\) and \(2^{768}\) for \(0.9373\). At \(2^{342}\) the displayed fraction is the smallest nine-place decimal meeting the target comparison in §5 with the stated levels. The last row is within \(2\cdot10^{-20}\) of \(\sqrt q\). These are paper bounds with exact computational certificates. The root-imported Lean theorem gives \(24/25\) for \(N\ge2^{1024}\). [Previous finite and limiting bounds, Theorem 1](../upper-slope/NOTES.md) · [Lean theorem](../../../ErdosSwarm/Erdos530Gap96/Main96.lean) · [Exact checker](check.py)

**Corollary 2.** Every rational \(c>\sqrt q\) has a computable finite cutoff in Theorem 1's conclusion. More precisely,
\[
 \ell(N)/\sqrt N\ \le\ \sqrt q+O\big(N^{-1/20}(\log N)^{2/5}\big).
\]
Section 6 gives the level choices. Thus the finite coefficients from this argument have infimum \(\sqrt q\).

## 1. A first container at the target density

**Lemma 3.** Suppose \(m\ge4096\), \(q m\le k\le 9m/10\), and \(p^3=24576\log(M)/m\le1\). Every Sidon \(I\subseteq[M]\) of size \(k\) lies in a set of size at most \(105m\) in a family of at most \(M^{\lfloor 2pm\rfloor+1}\) sets.

Let \(D\) be the \(\binom k2\) distinct positive differences of \(I\), and \(D^\pm=D\cup(-D)\). For any \(x\in[M]\), the interval \([1-x,M-x]\) contains at least \(|D|-k/2\) members of \(D^\pm\). To prove this, put \(a=\min(x-1,M-x)\) and \(b=M-1-a\). Every difference \(>b\) uses one point in each of the first and last \(a\) sites. If these two strips contain \(i,j\) points, there are at most \(ij\) such differences. The differences within the two strips supply at least \(\binom i2+\binom j2\ge ij-(i+j)/2\) distinct positive differences \(\le a\). The desired signed count is \(|D|-\#\{d>b\}+\#\{d\le a\}\), with \(d\in D\).

Call \(x\notin I\) exceptional if fewer than \(m/1024\) points \(a'\in I\) have \(a'-x\in D^\pm\). Split the sites into 13 cells by \(\lfloor13(x-1)/M\rfloor\). In one cell let \(B\) consist of its \(n\) exceptional points. Each \(T_x=(I-x)\setminus D^\pm\), \(x\in B\), has size at least \(k-m/1024\). For distinct \(x,y\), \(|T_x\cap T_y|\le1\) by uniqueness of the signed difference \(x-y\) in \(I\). If \(n>0\), the common ambient interval for these sets has at most \(M+\max B-\min B\le(1+1/13)M\) sites. It contains the full interval of displacements \([1-x,M-x]\) for any fixed \(x\in B\). Removing the signed differences there leaves at most \(D_{\rm av}\) sites, where \(D_{\rm av}=(1+1/13)M-k^2/2+k\).

Cauchy–Schwarz on the displacement multiplicities gives
\[
 n^2(k-m/1024)^2\le D_{\rm av}\,\big(nk+n(n-1)\big).
\]
If \(n\ge8m\), division by \(n^2 M\) would give
\[
 (q-1/1024)^2\le (1+1/13-q^2/2+1/4096)(1+9/80).
\]
The opposite strict inequality holds by rational squaring. The total number of exceptional points is therefore less than \(104m\).

For any other \(x\notin I\), every counted \(a'\) yields a unique triple \(a'+b'=c'+x\) in \(I\). A fixed vertex occurs at most once in each of the first two roles, by uniqueness of nonzero differences, and at most twice in the third role, by the Sidon sum property. Greedily taking supports and removing all intersecting triples gives at least \(m/12288\) disjoint supports of size at most three. Sample \(T\subseteq I\) with inclusion probability \(p\). Disjointness gives probability at most \(\exp(-p^3 m/12288)=M^{-2}\) that \(T\) contains none of those supports. A contained support makes \(T\cup\{x\}\) fail the Sidon condition. A union bound and \(\mathbb P(|T|>2pm)\le1/2\) therefore give a \(T\) of size at most \(2pm\) for which every point of \(C_1(T)=\{x:T\cup\{x\}\text{ is Sidon}\}\) outside \(I\) is exceptional. It contains \(I\) and has size at most \(105m\). Count the possible \(T\)'s by the geometric sum of \(M^j\) through \(\lfloor2pm\rfloor\). This proves the lemma. [Earlier one-step fingerprint argument, §§4–5](../upper-large-deficit/NOTES.md)

## 2. Keeping incidences at a multiply-listed outsider

Use a graph \(G\) from the five-rule refinement, with maximum degree below \(L\) at termination. Let \(S\) be independent and \(B\subseteq U\setminus S\), \(n=|B|>0\). Let \(J\) bound every ordered sum and nonzero signed difference count of \(S\). Write \(P\) for an upper bound on ordered progressions \(v+w=2a\) and \(Q_4\) for an upper bound on edge-free additive quadruples on \(S\cup B\). A quadruple uses four distinct points.

**Lemma 4.** For \(K>1,\ H\ge1,\ H^2\ge KnJ/(K-1)\), at most
\[
 D_*=\frac{2K^2n^2J}{H}+nL(1+300J+2H)+48P+100Q_4                 \tag{1}
\]
incidences can be discarded so that the remaining distances avoid the positive differences of \(S\) and occur at most twice. Each outsider has a single isometry or an absent map. In any surviving comparison \((x,a),(y,c)\) of distinct incidences, the maps at \(x,y\) send \((x,a)\) to \((c,y)\) and \((y,c)\) to \((a,x)\), respectively.

For an integer isometry \(g(z)=\pm z+d\), let \(w_g=|B\cap g(S)|\). List the heavy maps \(w_g\ge H\) and their inverses. For two distinct maps the images of \(S\) overlap at most \(J\) times, since the relative isometry is a nonzero translation or a reflection. If \(h\) maps are heavy and \(T\) is the sum of their weights, Cauchy–Schwarz on \(B\) gives
\[
 T^2\le n(T+h(h-1)J)\le nT+nJT^2/H^2.
\]
Thus \(T\le Kn\), \(h\le Kn/H\). The inverse-closed list has at most \(2Kn/H\) members and total weight at most \(2Kn\), since each added inverse has weight below \(H\).

Use the graph-edge, progression, edge-free quadruple and seed-completion deletions of the distance packing lemma. Their combined cost is at most \(nL(1+300J)+48P+100Q_4\). Briefly, an incidence realizing an internal seed distance, or an equal-distance comparison of two incidences, has a shared endpoint, an edge-free quadruple, or a graph edge. In the seed-distance comparison a fixed edge has at most \(3J\) seed completions. This also applies to an outsider–outsider edge in the second comparison. The cited count allows 24 orderings per quadruple and six per progression. After these deletions, each remaining comparison has a crossed edge \(xc\) or \(ya\). For a fixed crossed edge \(xc\) there are two maps sending \(x\) to \(c\). For each unlisted one remove the incidences \((x,a)\) with \(g(a)\in B\), fewer than \(H\) of them. This costs at most \(2nLH\) and also treats \(ya\) in the reverse direction, since the list is inverse-closed. [Distance packing lemma and counting details, §3](../upper-deletion-sharper/NOTES.md)

At \(x\) choose, among listed maps sending \(x\) into \(S\), one of largest weight, breaking ties by a fixed order. For each other eligible map \(g\) remove the incidences \((x,a)\) with \(g(a)\in B\). Charge them to \(g\) and the chosen map. A pair \(g,h\) is eligible at at most \(J\) outsiders, by applying the overlap bound to \(g^{-1},h^{-1}\). It costs at most \(J\min(w_g,w_h)\) in total. The sum of the pairwise minima is at most half the list size times the sum of the weights, which gives the first term of (1). In every comparison left, both directed maps must be chosen. The partner of \((x,a)\) is determined by the chosen map at \(x\), which proves the lemma.

We recall precisely how the accepted kernel certificate uses this property. Place a seed point \(a\) at \(y_a=R(a-1/2)/M\) and give it mass \(R/m\), obtaining \(\mu\). Write \(E_W(\mu)\) for its kernel energy and \(L_x\) for the nonnegative, endpoint-weighted kernel at an outsider with its assigned map. Put \(W_0=W(0)=9410/93\) and \(V_S=\sum_{d>0}(r_S(d)-1)_+\) for the excess of positive-difference multiplicities. Lemma 4 gives
\[
 E_W(\mu)+\frac{R}{m}\sum_{x\in B}\int L_x\,d\mu
 \le R+\frac{W_0 R^2}{m^2}(2D_*+2V_S+|S|).                       \tag{2}
\]
Indeed the transferred weights cancel at a repeated distance by the two assigned maps. A discarded incidence costs at most \(2W_0\). The seed diagonal and multiplicities give the two remaining terms. At \(R\ge1\) a multiple of \(1/80\), the certified lower bound for any nonnegative atomic measure \(\nu\) on \([0,R]\) is
\[
 E_W(\nu)+\int L_x\,d\nu\ge2\nu([0,R])-R+\beta.                  \tag{3}
\]
The radius, kernels, transfer function and all grid witnesses are those of the accepted proof. [Upper bound (5) and grid certificate (6)](../upper-slope/NOTES.md) · [Independent certificate replay](../upper-slope/VERIFY.md)

## 3. Two refinements and their records

Fix \(m_0\) from a row and let \(m\ge m_0\). For the moment take a rational target \(\kappa\ge q\) with \(\kappa+1/m_0\le9/10\), and put \(k=\lceil\kappa m\rceil\). We need only cover Sidon sets \(I\) of size exactly \(k\).

**First refinement.** Apply the usual five rules at level \(L_1\) to a container of Lemma 3. Its record \(F_1\subseteq I\) has size at most \(f_1m\), \(f_1=12\cdot105/L_1\), determines the output, and leaves \(S=I\setminus F_1\) independent. If at least \(m\) outsiders remain, take \(n=\lceil m\rceil\) of them. Then \(|S|+n\le2m,\ n\le Cm\) with \(C=33/32\). In any induced subset of a terminal graph the edge, stored-triple and active-quadruple degree bounds still apply. Thus \(Q_4\le2mL_1^3\) and \(P\le18m^{3/2}\sqrt{L_1}\) by the energy count below, using \(L_1^2\le2m\) and \(39\cdot2^3<18^2\). Here \(S\) is Sidon, so \(J=2,V_S=0\). [Five rules](../upper-canonical-deletion/NOTES.md) · [Usual record bound, §1](../upper-sharper-threshold/NOTES.md)

Use \(K=2,\ H=3\sqrt m,\ R=1\) in (1)–(3). With \(n/m\ge1\), average (3) using the nonnegativity of \(L_x\). The upper error in (2) is at most
\[
 E_1=W_0\left[\frac{32C^2}{3\sqrt{m_0}}+
 2CL_1(601/m_0+6/\sqrt{m_0})+
 96\cdot18\sqrt{L_1/m_0}+(400L_1^3+1)/m_0\right].
\]
The inequality \(E_1<2(\kappa-f_1)-2+\beta\), checked in §5, contradicts (3). Hence the first output \(F_1\cup U_1\) has fewer than \(k+m\le Am\) points, with \(A=19/10\). Keep the outputs of this size and use the whole set \(F_1\cup U_1\) as the next input.

**Lemma 5 (final refinement).** Use the same five rules on at most \(Am\) points with the following eligibility thresholds in priority order.

| Object queried | Minimum degree | Positive answer |
|---|---:|---|
| Vertex in graph edges | \(L\) | Record it and remove its graph neighbors |
| Pair in stored triples | \(2L\) | Record it and remove the third points |
| Vertex in stored triples | \(8L^2\) | Record it and insert the complementary edges |
| Pair in active quadruples | \(16L^2\) | Record it and insert the complementary edges |
| Vertex in active quadruples | \(1024L^3\) | Record it and insert the complementary triples |

Here \(L\ge1024\). Let \(u=|U|/m\) at termination. For any \(l\le u\), \(0\le l\le A\), put
\[
 d=A-l,\qquad e=3d+l/2,\qquad z=24d+8l/3+(2+2/L)e,\qquad
 f_l=(d+e/8+z/1024)/L.                                            \tag{4}
\]
Then \(|F|\le f_l m\). For an independent \(S\subseteq U\) we may take \(J=32L^2+8L\). On any subset of at most \(n_0\) vertices put \(Q_4=1024 n_0 L^3\). Then \(V_S\le4Q_4\) for \(S\) in that subset and \(P\le\sqrt{39 n_0^3 L}\) if \(1024L^2\le n_0\).

*Proof.* Keep precisely the original update rules. A negative vertex query removes the vertex and a negative pair query inserts the pair as an edge. Recorded points leave \(U\). Stored triples contain no graph edge. An active quadruple contains neither a graph edge nor a stored triple. Consequently a Sidon target stays in \(F\cup U\) and independent on \(U\). A query is positive exactly when its queried set lies in the final record, so that record replays the deterministic run.

Before a batch of new edges, graph degrees are below \(L\). A rule 3 batch adds fewer than \(2L\) neighbors at any vertex by rule 2. A rule 4 batch adds at most three, since a triple has at most three additive completions. Thus graph degrees stay at most \(3L\). Before rule 5, stored degrees at a vertex and a pair are below \(8L^2,2L\). Its batch adds fewer than \(16L^2\) triples at a vertex by rule 4, and at most three at a pair. The resulting bounds are \(24L^2\) and \(2L+2\).

Write \(w\) for the number of vertices removed. Charge disappearing edges to their first removed endpoint and count final edges by their degrees. At most \(3Lw+L|U|/2\) edges were inserted. A triple can disappear at a vertex removal or when an inserted edge makes it redundant. Including final triples, the number inserted is at most \(24L^2w+8L^2|U|/3+(2L+2)\#\{\text{edge insertions}\}\). Positive answers in rules 1 and 2 record at most \(w/L\) points together. For rules 3 and 4, each point recorded costs at least \(8L^2\) fresh edge insertions. Rule 5 spends at least \(1024L^3\) fresh triples per recorded vertex. Substituting \(w/m\le A-u\) gives (4) at \(u\). Each expression on its right decreases with \(u\), so (4) holds at \(l\).

In a matching of \(j\) equal-sum or equal-positive-difference pairs in \(S\), each two pairs give a distinct edge-free quadruple. There are at most \(j(16L^2-1)/2\) active ones. Each remaining one contains a stored triple through a complete matched pair. There are at most \(j(2L-1)\) such triples and each determines the other pair. Thus \(j\le16L^2+4L-2\) for \(j>0\). Off-diagonal pairs of a common sum form one matching. For a fixed positive difference the edges form paths and split into two matchings. Counting both sum orders and a possible diagonal gives the stated \(J\). [Matching argument, §1](../upper-sharper-threshold/NOTES.md)

The active quadruples on the subset number at most \(1024n_0L^3/4\). Each of at most \(8n_0 L^2/3\) stored triples has at most three completions. This gives the claimed edge-free bound \(Q_4\). For the ordinary first pass the same count gives \(Q_4=n_0 L_1^3\). Comparisons of two distinct occurrences of a positive difference in \(S\) give two disjoint comparisons per quadruple or a progression. At a midpoint with \(j'\) progressions the outer pairs give \(\binom{j'}2\) quadruples, and \(j'\le1+\binom{j'}2\). Hence \(V_S\le |S|+3Q_4\le4Q_4\). On the whole subset the remaining quadruples are covered by at most \(n_0L/2\) graph edges with at most \(3n_0\) completions each. The ordered sum energy is consequently at most \(2n_0^2+4n_0+12(Q_4+3n_0^2L/2)\le39n_0^2L\) when \(Q_4\le n_0^2L\). Indeed the energy equals the zero-difference contribution plus twice the sum of squared positive-difference counts, and counting the comparisons gives the displayed bound. Cauchy–Schwarz over sums \(2a\) gives \(P\). This also proves the progression estimate used in the first pass. [Energy and seed-window bounds, §2](../upper-deletion-sharper/NOTES.md)

## 4. Width of the final graph

Take \(S\) maximum independent in a final graph and write \(x=|S|/m,\ t=u-x\). Retain only graphs with \(|S|+|F|\ge k\). Since \(f_0<3/L\) in (4) and \(q-3/L\ge7/8\), their \(u\) lies in \([7/8,A]\). Subdivide at \(7/8\), at \(1+i/64\) for \(0\le i\le57\), and at \(A\). This gives 59 intervals. For one interval \([l,h]\), use \(f=f_l\) from (4). Thus \(x\ge\kappa-f\) in that interval.

**Lemma 6.** When \(h\le1\), \(x+\delta t\le1\). For \(h>1\) put \(r=\max(1,q/(h-1)-\rho)\), \(J=32L^2+8L\) and
\[
\begin{aligned}
 a_0&=\frac{W_0}{\sqrt{m_0}}
       \left(\frac{1024 C^2 J}{6L}+24CL^2\right),\\
 a_1&=2W_0CL(1+300J)/m_0,\\
 a_2&=W_0\left(96\cdot17\sqrt{L/m_0}
             +(208\cdot1024 A L^3+C)/m_0\right),\\
 \omega&=A(1+8\cdot1024 L^3)/m_0,\qquad R_* = 2\delta/\eta+\rho .
\end{aligned}
\]
If \(1024L^2\le Am_0\), \(0<\eta\le1/32\), and
\[
\kappa-f\ge q+\eta,\qquad \omega\le\eta^2/4,\qquad
64R_*\le m_0,\qquad a_0/\sqrt r+a_1+a_2R_*<2(1-\rho)\eta,         \tag{5}
\]
then \(x+\delta t<1+\eta\).

*Proof.* The first case follows from \(x+\delta t\le u\). In the second case Lemma 5 gives \(Q_4=1024AmL^3\) and \(P\le17m^{3/2}\sqrt L\), since \(39A^3<17^2\). The accepted seed-window inequality at width \(\eta M/2\) gives
\[
 x^2\le (1+\eta/2)\left(1+\frac{2(|S|+2V_S)}{\eta M}\right)
       \le(1+\eta/2)^2
\]
by the bound on \(\omega\). Thus \(\theta=(1-x+\eta)/\delta\) belongs to \([\eta/(2\delta),1]\). [Seed-window inequality (5)](../upper-deletion-sharper/NOTES.md)

Suppose \(t\ge\theta\). Take \(n=\lceil\theta m\rceil\) outsiders and let \(R\) be the nearest multiple of \(1/80\) to \(1/\theta\). Put \(v=R\theta\). We have \(u=x+t\ge1+\eta+q\theta\), hence \(r\le R\le R_*\). Rounding gives \(|v-1|\le\rho\theta\) and \(n\le Cm/R\), since \(R/m\le1/64\). In (1) use \(K=16,\ H=6L\sqrt{m/R}\). Its hypotheses hold because \(H\ge1\) and \((16/15)CJ\le36L^2\). Divide the error term of (2) by \(R\). The multiply-listed deletions contribute at most \(W_0\,1024C^2J/(6L\sqrt{mR})\), and the \(2H\) deletions at most \(W_0\,24CL^2/\sqrt{mR}\). The other edge terms give \(a_1\). The progressions, quadruples, difference excess and diagonal give at most \(a_2R\), using \(|S|\le(1+\eta/2)m\le Cm\). All bounds improve with \(m\). Thus the error divided by \(R\) is at most \(a_0/\sqrt R+a_1+a_2R\).

Apply (3) to \(\mu/v\), multiply by \(v^2\), and average over the \(n\) outsiders. Since \(Rn/m\ge v\) and the local kernels are nonnegative, the left side of (2) is at least \(2vRx-v^2(R-\beta)\). Its excess over \(R\), divided by \(vR\), is at least
\[
 \beta\theta-2(1-x)-(v-1)^2/v
 \ \ge\ (\beta-\rho^2)\theta-2(1-x)=2\eta.
\]
Here \((v-1)^2/(v\theta)=(R-1/\theta)^2/R\le\rho^2\). As \(v\ge1-\rho\), (5) contradicts this lower bound. It follows that \(t<\theta\), as required. [Scaling of the endpoint-weighted certificate, §§4–5](../upper-slope/NOTES.md)

## 5. Counting surviving targets and evaluating the cutoffs

Retain each site independently with probability \(q\). For one graph let \(X\) be its surviving independence number. For \(y\ge1\) put \(A_y=1+q(y-1)\), \(B_y=1+(1-\delta^2)(y-1)\). The graph moment lemma and \(B_y\le A_y^{1+\delta}\) by Bernoulli's inequality give
\[
 \mathbb E y^X\le A_y^{m(x-t)} B_y^{mt}\le A_y^{m(x+\delta t)}
 \le A_y^{m(1+\eta)} .
\]
Use \(\eta=0\) for the first interval. The function \(\log A_{\exp v}\) has value zero and slope \(q\) at zero. Its second derivative is \(p_v(1-p_v)\le q\delta\) for \(v\ge0\), since \(p_v=qe^v/A_{\exp v}\ge q>1/2\). A surviving Sidon target in this graph requires \(X\ge(\kappa-f)m\). With \(z=\kappa-f-q(1+\eta)>0\), Markov's inequality at \(v=z/(q\delta(1+\eta))\) bounds this event by \(\exp(-mz^2/(2q\delta(1+\eta)))\). [Graph moment lemma, §5](../upper-threshold/NOTES.md) · [Deletion tail, §4](../upper-sharper-threshold/NOTES.md)

For a record of size at most \(fm\) in at most \(Am\) points, weighting each subset by \((f/A)^{|F|}\) bounds its log count by \(mf(1+\log(A/f))\). Each record determines its output. The same estimate in the first pass uses \(A=105\) and \(f=f_1\). Thus an upper bound for the normalized log count in an interval, **including** factors for the binomial mode and all 59 intervals, is
\[
 K_l=(2p+1/m)\log M+
 f_1(1+\log(L_1/12))+f_l(1+\log(A/f_l))
 +(\log M+\log 2+\log 59)/m .                                    \tag{6}
\]
The first term comes from Lemma 3 and \(M+1\le2M\) accounts for the mode. At fixed levels this bound decreases with \(m\) for \(\log m>4\). Indeed its nonconstant terms are multiples of \((\log m)^{4/3}m^{-1/3}\), \((\log m)/m\) and \(1/m\). We evaluate it at \(m_0\).

**Exact choice of the target.** For \(h>1\), let \(a=a_0/\sqrt r+a_1+\rho a_2\). The checker takes an upper enclosure of
\[
 \max\left(2\sqrt\omega,\,
       \frac{a+\sqrt{a^2+16(1-\rho)\delta a_2}}{4(1-\rho)}\right)
\]
and adds \(1/m_0\) for \(\eta\). The quadratic root enforces the last strict inequality of (5). For all intervals together choose \(\kappa\) by adding \(1/m_0\) to the maximum in (7), using upper enclosures for the square roots and costs.
\[
 1-\beta/2+f_1+E_1/2,\qquad
 q+\eta+f_l,\qquad q(1+\eta)+f_l+\sqrt{2q\delta(1+\eta)K_l}.       \tag{7}
\]
These expressions ensure the first-pass contradiction, the range of \(\theta\), and the strict deletion comparison \(K_l<z^2/(2q\delta(1+\eta))\), respectively. Summing the resulting probabilities over all graphs and all intervals gives a total strictly below \(1/(M+1)\).

Set \(M=\lfloor N/q\rfloor\). Then \(N<(M+1)q\le N+q<N+1\), so \(N\) is a mode of the binomial survivor count, of probability at least \(1/(M+1)\). Some host of exactly \(N\) points therefore contains no size-\(k\) Sidon subset. Every Sidon subset has size at most \(k-1<\kappa m\le c\sqrt N\), since \(M\le N/q\) and \(\kappa^2\le c^2q\). Also \(N\le M\le2N\). For the entries \(\lceil q\,2^B\rceil\) of Theorem 1, set \(m_0=2^{B/2}\). For \(N_0=2^{342}\), set \(m_0=\lfloor\sqrt{\lfloor 2^{342}/q\rfloor}\rfloor\), the largest integer threshold for \(m\) available at that \(N_0\). These choices ensure \(m\ge m_0\). [Exact-size argument](../upper-deletion-constant/NOTES.md)

The checker verifies \(p<1\), both level-square bounds, both height hypotheses, the first-pass energy margin, \(q<\kappa\le9/10-1/m_0\), each seed-window and radius condition, every strict deletion comparison, \(\kappa^2\le c^2q\), and the host cutoff and its predecessor for \(m_0\). Roots use integer squaring or cubing with outward dyadic bounds. For logarithms the checker reduces to \(1\le y\le2\) and sums ten terms of \(2\operatorname{atanh}((y-1)/(y+1))\), with a geometric upper bound on the positive tail. All decisions use rational arithmetic. In the \(2^{342}\) row, (7) gives \(\kappa=0.87859897006785\ldots\). Exact squaring gives
\[
 (0.937378480)^2 q < \kappa^2 \le (0.937378481)^2 q .
\]
This last test fixes both levels and the interval partition. Together the row checks prove Theorem 1. [Reproducible arithmetic](check.py)

**Where the old cutoff was spent.** At \(m=2^{171}\), keep the former \(0.94\) row's \(\gamma=1/400,\ \eta=\gamma/4\). The original outer seed size, stopping and packing bounds still pass, as do its final record fraction, seed window and heavy-map size conditions. But the linear term \(64W_0m^{-1/8}R\) of its incidence error already exceeds \(1.91\) times the allowance \(2\eta(1-\rho)R\). Its normalized counting bound exceeds 67 times its deletion rate. For integer \(b\ge171\) and \(m=2^b\), the two endpoint incidence tests first both pass at \(b=179\). The count first falls below the tail rate at \(b=223\), giving \(2^{446}\) with the old parameters. The checker encloses \(m^{1/16}\) between successive multiples of \(2^{-32}\) and tests both sides of each crossing. The old errors and costs decrease with \(b\), while its rate increases as its record fraction falls. Lemma 3 removes the old \(m^{-1/8}\log m\) outer cost. Lemmas 4–6 reduce the other two losses by charging incidences individually, increasing the thresholds for active quadruples, and using the terminal size for both the record count and the radius. [Original finite conditions (3), (11) and (12)](../upper-slope/NOTES.md)

## 6. A finite cutoff for every coefficient above \(\sqrt q\)

*Proof of Corollary 2.* Take \(b=128+32j\), \(m_0=2^b\),
\[
 L_1=2^{\lfloor(b-32)/3\rfloor},\qquad
 L=2^{\lfloor(b+\lfloor\log_2 b\rfloor)/5\rfloor-5}.
\]
Then \(L_1\asymp m_0^{1/3}\) and \(L\asymp(m_0\log m_0)^{1/5}\). In \(E_1\) only \(400W_0L_1^3/m_0\) can fail to tend to zero, and it is at most \(400W_0\,2^{-32}<\rho^2\). Thus the first expression in (7) is eventually below \(q\). The two level-square conditions hold eventually. The heavy-map comparisons hold for \(L\ge1024\).

Uniformly over the fixed intervals, \(a_0=O(L^2/\sqrt{m_0})\), \(a_1=O(L^3/m_0)\), and \(a_2=O(\sqrt{L/m_0}+L^3/m_0)\). Write \(g=m_0^{-1/10}(\log m_0)^{2/5}\). The quadratic formula in §5 gives \(\eta=O(g)\), since \(a_0=O(g)\) and \(\sqrt{a_2}+\sqrt\omega=o(g)\). On intervals with \(h>1\), \(\eta\ge2\sqrt{\omega}\) also gives \(R_*=o(m_0)\). The record fractions are \(O(1/L_1)\) and \(O(1/L)\). In (6) the first two costs are \(O(m_0^{-1/3}(\log m_0)^{4/3})\), and the final record cost is \(O((\log L)/L)=O(g^2)\). Thus (7) gives \(\kappa=q+O(g)\), and the upper target and all remaining domain conditions hold eventually. The fixed absolute root rounding unit is at most \(2^{-48}/m_0\), and the logarithm bounds have the same orders as the logs they enclose.

The search skips parameter choices outside the sufficient range. For every rational \(c>\sqrt q\), testing these rows eventually gives \(\kappa^2\le c^2q\). For the rate, use the largest \(2^b\le\sqrt{\lfloor N/q\rfloor}\) in this progression. Consecutive values of \(m_0\) differ by a fixed factor \(2^{32}\), so \(g=O(N^{-1/20}(\log N)^{2/5})\). The host argument in §5 proves the corollary.

## Reproduction and sources

From the repository root run

~~~sh
python3 -B experiments/erdos530/upper-slope-threshold/check.py
python3 -B experiments/erdos530/upper-slope-threshold/check.py --coefficient 0.937293727307507376983352
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-slope/grid.py
scripts/check.sh
~~~

The new checker uses the Python standard library. Its finite examples test signed displacement counts, disjoint triple supports, isometry selection and the inverse maps at surviving comparisons. A 32-point Sidon example has two heavy reflections of weights 32 and 16. The selection discards 16 of the 32 incidences at their common outsider. The inherited NumPy grid replay covers 426,981 reflected arm pairs with 40,380 witnesses, including 1,861 extensible cases. The inequalities for arbitrary sizes follow from the proofs above. [Accepted grid verifier](../upper-slope/grid.py)

Phal and Gemini give the interval fingerprint and random-host upper-bound method. Bailleul and Riblet prove the lower coefficient \(1/(3\sqrt3)\). The October 2026 sidon-palomar report is the earliest proof of \(2/(3\sqrt3)\) in the offline collection, followed by Park's independent proof. The wider literature was unavailable offline. [Phal and Gemini, §§3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
