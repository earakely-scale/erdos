# A slope below 7.39 for Erdős #530

Let \(\ell(N)\) be the minimum, over \(N\)-element sets of reals, of the largest size of a Sidon subset. Sidon means that distinct unordered pairs have distinct sums, including doubles. Put
\[
 s=\frac{216000}{29243},\qquad \delta=1/s,\qquad q=1-\delta=\frac{186757}{216000}.
\]

**Theorem 1.** One has
\[
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}\le\sqrt q<0.92984716 .
\]
In every row below, each integer \(N\ge\lceil q 2^j\rceil\) admits an \(N\)-element subset of \([2N]=\{1,\ldots,2N\}\) whose Sidon subsets all have size strictly less than \(c\sqrt N\).

| \(j\) | \(c\) |
|---:|---:|
| 214 | 0.94 |
| 232 | 0.935 |
| 272 | 0.931 |
| 332 | **0.93** |
| 364 | 0.9299 |
| 452 | 0.92985 |

The preceding slope was \(256000/31099\), with limiting coefficient below \(0.93729373\). Two observations give the improvement. The outsiders assigned to one isometry form an isometric copy of part of the seed. Counting distances in this copy rules out the large-outsider regime. For fewer outsiders, rounding the two sides of an isometry with related phases makes the transfer of weight at a repeated distance exact on the grid. The results here are proved on paper with exhaustive integer and rational certificates. The root-imported Lean theorem gives \(24/25\) for \(N\ge2^{1024}\). [Preceding slope](../upper-slope/NOTES.md) · [Preceding finite thresholds](../upper-slope-threshold/NOTES.md) · [Lean theorem](../../../ErdosSwarm/Erdos530Gap96/Main96.lean)

## 1. Counting the outsiders assigned to one isometry

Write \(m=\sqrt M\). Let \(S\) be an independent seed in a terminal graph on \(U\subseteq[M]\), and take \(B\subseteq U\setminus S\). We use the following output of distance packing. Discard at most \(D\) incidences of \(B\times S\). The surviving unsigned distances avoid the positive differences of \(S\) and each occurs at most twice. An outsider \(u\) has an assigned integer isometry \(g_u\) with \(g_u(u)\in S\), or has no map. If two distinct surviving incidences \((u,a),(v,c)\) have equal distance, then \(g_u(u)=c,\ g_u(a)=v\) and \(g_v=g_u^{-1}\). The two images determine the isometry since \(u\ne a\). In particular an incidence at an outsider without a map has no surviving partner. Both versions of the packing lemma give this property. [Original packing, §§1–2](../upper-slope/NOTES.md) · [Incidence-by-incidence packing, Lemma 4](../upper-slope-threshold/NOTES.md)

Let \(V=\sum_{d>0}(r_S(d)-1)_+\) for the positive-difference multiplicities of the seed. Put
\[
 x=|S|/m,\qquad b'=|B|/m,\qquad e_0=(|S|+2V+2D)/M .
\]
For each assigned map \(g\), let \(B_g=\{u:g_u=g\}\), and put \(h=\max_g|B_g|/m\), taking zero for the empty maximum.

**Lemma 2.** For every \(\theta>0\),
\[
 x+(\sqrt2-1)h\le\sqrt{(1+\theta)(1+e_0/\theta)},\qquad
 x^2+b'(2x-h)\le 2+e_0 .                                               \tag{1}
\]

*Proof.* For one group set \(A_g=g(B_g)\subseteq S\). Give the points of \(A_g\cup B_g\) weight \(1/\sqrt2\) and the other points of \(S\) weight one. Their total weight is \(|S|+(\sqrt2-1)|B_g|\) and the sum of squared weights is exactly \(|S|\). At each positive distance, internal pairs of \(B_g\) correspond to distinct pairs in \(A_g\). Each such pair and its image together have weight product sum one. Thus all pairs internal to the seed or internal to the group contribute at most \(r_S(d)\). The good cross-distances avoid these internal distances. A singleton cross-incidence has weight product at most one. At a surviving double inside \(B_g\times S\), the seed points are the assigned images of the two outsiders, hence both are in \(A_g\). The two products are \(1/2\) each. Restoring the discarded cross-incidences increases total excess above one per positive distance by at most \(D\). The resulting weighted excess is at most \(V+D\). Apply the weighted sliding-window inequality with window \(\theta M\). It bounds the square of the total weight divided by \(M+\theta M\) by \(1+(|S|+2V+2D)/(\theta M)\). The empty-group case uses the seed alone. [Weighted window inequality (5)](../upper-deletion-sharper/NOTES.md)

For the second assertion, each repeated surviving incidence at \(u\in B_g\) has its partner's outsider in \(B_{g^{-1}}\). Given that outsider \(v\), the seed point is fixed as \(g^{-1}(v)\). Hence at most \(|B|hm\) surviving incidences have a partner. There are at least \(|B||S|-D-|B|hm/2\) distinct cross-distances and at least \(\binom{|S|}{2}-V\) distinct seed distances. Together they occupy at most \(M-1\) positive integers. Multiplication by \(2/M\) proves (1). \(\square\)

Write \(\xi=1/128\). If \(e_0\le\xi^2\), (1) at \(\theta=\xi\) gives \(x\le1+\xi\) and \(h\le(5/2)(1+\xi-x)\), since \(1/(\sqrt2-1)<5/2\). Define
\[
 T(z,b)=z^2+b\{2z-(5/2)(1+\xi-z)\}.
\]
For \(z\ge43/50\) the expression in braces is positive and \(T\) increases in \(z,b\). The rational checks give
\[
 T(43/50,1)>2+\xi^2,\qquad
 T(1-\delta b,b)>2+\xi^2\quad(5/6\le b\le1).                      \tag{2}
\]
For the latter it suffices to check both endpoints because the coefficient of \(b^2\) is \(\delta^2-9\delta/2<0\). Thus \(x\ge43/50,\ b'\ge1\) is impossible at this error. Also impossible is \(x\ge1-\delta b,\ b'\ge b\) with \(5/6\le b\le1\). [Rational comparisons and finite group example](check.py)

## 2. Rounding the two sides of an isometry

Use grid density \(d=240\) and radius \(R=n/d\), with \(n\ge288\) divisible by eight. The symmetric kernel on integer node displacements is
\[
 K_r=\frac{287}{1024}{\bf1}_{r=0}+
      \sum_{(k,w)}\frac{w(k-|r|)_+}{1024k^2},\qquad
 (k,w)=(42,54),(108,99),(132,89),(156,332),(192,163).
\]
Let \(W(r/d)=dK_r\) and interpolate linearly. This is an even, nonnegative, decreasing-on-the-positive-axis kernel of integral one, since \(\sum_{r\in\mathbb Z}K_r=1\). Write \(W_0=W(0)\) and \(e_n(j)=\min(j,n-j)\) for nodes inside the interval.

Define a transfer amount \(P(r,t)\) for integer radius \(r\ge0\) and endpoint distance \(t\ge0\). In the table, the eight columns have depth knots \(135j/7\) for \(j=0,\ldots,7\). Clip the depth at 135. Interpolate bilinearly between the indicated radii and depths, round to the nearest integer with ties upward, and clip to the range from zero to \(\lfloor4096d\sum w(k-r)_+/(1024k^2)\rfloor\). Divide the result by 4096. For \(r\ge192\) the amount is zero. In particular \(0\le P(r,t)\le dK_r\).

| \(r\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 2477 | 2477 | 1310 | 1159 | 591 | 591 | 245 | 0 |
| 42 | 3111 | 848 | 848 | 357 | 196 | 94 | 94 | 0 |
| 78 | 2015 | 348 | 185 | 185 | 185 | 0 | 0 | 0 |
| 108 | 1103 | 614 | 176 | 176 | 176 | 109 | 0 | 0 |
| 132 | 569 | 569 | 569 | 563 | 337 | 140 | 0 | 0 |
| 156 | 152 | 152 | 152 | 152 | 0 | 0 | 0 | 0 |
| 192 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

A linear program on sampled centers and mass vectors proposed the weights and transfer amounts. Lemma 4 verifies the displayed integers on the full domain.

Place an integer site \(a\) at \(y_a=R(a-1/2)/M\) and take \(\mu=(R/m)\sum_{a\in S}\delta_{y_a}\). In the new coordinates an assigned isometry has the form \(g(z)=\epsilon z+c\), \(\epsilon=\pm1\). For a uniform phase \(v\in[0,1)\) let \(Q_v(z)=\lfloor dz+v\rfloor\). Round the image side with phase
\[
 v'=\{\epsilon v-dc\}.
\]
There is an integer isometry \(G\) of sign \(\epsilon\) with \(Q_{v'}(g(z))=G(Q_v(z))\) simultaneously for the finitely many points used, outside a null set of phases. This follows by taking floors of \(\epsilon(dz+v)-\lfloor\epsilon v-dc\rfloor\). The phase transformation preserves uniform measure and the one for \(g^{-1}\) sends \(v'\) back to \(v\). It therefore gives the inverse integer map on reversing a surviving comparison.

For a physical outsider at \(y\) and seed position \(z\), put \(i=Q_v(y),\ j=Q_v(z),\ r=|j-i|\). Give the incidence weight \(2dK_r\) when the map is absent or \(G(j)\notin[0,n]\). Otherwise give it
\[
             dK_r+P(r,e_n(i))-P(r,e_n(G(j))).                       \tag{3}
\]
Denote its phase average by \(L_{y,g}(z)\). All these weights lie between zero and \(2dK_r\). In a surviving double, the other outsider is \(g(z)\) and its seed point is \(g(y)\). At the paired phase its transfer terms in (3) are exchanged and its displacement has the same absolute value. Thus the two phase averages sum to \(2W(z-y)\). Indeed a difference of two coordinates rounded with the same phase takes the two neighboring integer differences with the linear interpolation probabilities.

**Lemma 3.** With the packing data of §1 and \(E_W(\mu)=\iint W(z-z')\,d\mu(z)d\mu(z')\),
\[
 E_W(\mu)+\frac Rm\sum_{u\in B}\int L_{y_u,g_u}\,d\mu
 \le R+W_0 R^2 e_0 .                                                  \tag{4}
\]
*Proof.* Each good positive distance outside the seed spends at most twice its kernel weight, by (3). Each represented seed distance contributes two orders before restoring repetitions. The available sum is \(2\sum_{k\ge1}W(Rk/M)\le M/R\) by right rectangles. The seed diagonal and excess, and the discarded incidences, cost at most \(W_0(|S|+2V+2D)\). Multiply by \(R^2/M\). \(\square\)

## 3. The integer energy certificate

**Lemma 4.** For the radii in §2, a nonnegative finite atomic measure \(\nu\) on \([0,R]\), and any center \(y\) and map with \(y,g(y)\in[0,R]\) or absent map,
\[
             E_W(\nu)+\int L_{y,g}\,d\nu
                  \ge 2\nu([0,R])-R+\beta,\qquad \beta=271/1000 .    \tag{5}
\]

*Proof.* Fix the source phase. After reflecting the image nodes if necessary, the integer isometry sends \(j\) to \(s_0+j-i\) where \(s_0\in[0,n]\) is the image of the rounded center. Formula (3) is invariant under this reflection of the image. Simultaneous reflection on both sides lets us take \(i\le n-i\). Write \(L_j\) for the resulting row of weights. An absent map dominates every such row coordinatewise.

Let \(z_j\ge0\) be \(d\) times the rounded mass at node \(j\). For the matrix \(K=(K_{j-j'})_{0\le j,j'\le n}\) put \(T=K-aI,\ a=287/1024\). Each broad tent counts common length-\(k\) integer windows, so \(T\) is positive semidefinite. For any vector \(c\), expanding \((z-c)^TT(z-c)\ge0\) and minimizing each remaining scalar square on the nonnegative half-line gives
\[
 z^TKz+\sum_j L_jz_j\ge 2\sum_j z_j-
 \left(c^TTc+\frac1a\sum_j(1-L_j/2-(Tc)_j)_+^2\right).               \tag{6}
\]
The integer checker verifies that the parenthesis is at most \(n-d\beta\) for every row. Dividing by \(d\) and averaging the phase gives (5), since the rounded kernel energies have expectation \(E_W(\nu)\).

Here are the finite checks and their extension to every length. The support of the row is \(|j-i|<k_*=192\). For each block of image centers, use the least local weight over the block at each node. The checker floors the kernel height to units \(1/4096\), then takes the largest opponent transfer at each offset. A position outside the image interval contributes the full singleton weight. If \(s_0\) and \(n-s_0\) are both at least \(k_*+135\), every point of the active support sees the last depth column on the image side. One representative covers that whole range. Bisect a block until (6) holds for its lower row.

Trial charges have units \(1/U_c\) with \(U_c=2^{16}\). For \(C_j=U_cc_j\) each broad window potential is computed by a second difference of the twice-integrated charge sequence. Summing the individual downward roundings gives integers \(p_j\le U_c(Tc)_j<p_j+5\). The code upper bounds \(U_c(1-L_j/2)\) by an integer \(b_j\). It verifies
\[
 \sum_j\{287 C_j(p_j+5)+1024(b_j-p_j)_+^2\}
       \le 287 U_c^2(n-d\beta).
\]
This implies the required cost because the proposed charges are nonnegative. The proof uses only this checked inequality. Bounds for the intermediate signed 64-bit integers and a direct rational comparison for the convolution appear in the checker. [Integer certificate and table](certificate.py)

Clip each source arm \(i,n-i\) to \(C_*=768\). The resulting length is at least 288. At every clipped pair with both arms below the cap, the checker visits all reflected centers on the required progression. At each pair with an arm of length \(C_*\) it checks that pair at its own length, including lengths outside the progression, with a cut halfway along each such arm. The trial vector equals one throughout \(k_*\) nodes on both sides of each cut, and the center is at distance at least \(2k_*\) from it. Inserting any number of unit charges there preserves the old broad potentials. All interactions crossing the cut see the same constant, and every inserted node has broad potential \(1-a\) and zero local row. The exact cost in (6) grows by \(1-a+a=1\) per inserted node.

All active offsets stay together when a cut is stretched, and the source depth, clipped at 135, is unchanged. For the new image center choose an old image center at the same distance from the near end whenever that distance is less than \(k_*+135\). Otherwise use the interior representative. This matches the translated partner weights and all exterior tests on the active support, since any stretched length before insertion is at least \(C_*>2(k_*+135)\). Both arms can be stretched independently. This proves (6) on the unbounded domain. \(\square\)

The replay covers 34,501 reflected arm pairs on the radius progression and 769 extensible centers. Across the base and extension checks it covers 21,287,095 center/shift cases with 516,096 certified shift intervals.

## 4. The slope of the terminal graph

**Theorem 5.** For the usual five-rule refinement on any initial container of size \(O(m)\) at level \(L=\lceil m^{1/8}\rceil\), write
\[
 x=\lim\alpha(G)/m,\qquad t=\lim(|U|-\alpha(G))/m
\]
along any convergent subsequence. Then \(x\le1\), and \(x+\delta t\le1\) whenever \(x\ge q\). The proof applies to any terminal family with bounded normalized size and the same \(o(M)\) bounds on seed excess and discarded incidences.

*Proof.* Take a maximum independent seed. In this refinement \(V=o(M)\) and, for any \(O(m)\) selected outsiders, \(D=o(M)\) by the accepted packing estimate at \(H=m^{3/4}\). Thus \(e_0=o(1)\). The seed window inequality at \(\theta M\), followed by \(\theta\downarrow0\), gives \(x\le1\). [Packing orders and seed estimate, Theorem 5](../upper-slope/NOTES.md)

For any fixed \(0<b<t,\ b\le1\), take \(\lceil bm\rceil\) outsiders for all sufficiently large members of the subsequence. If \(5/6\le b\le1\), (1) precludes \(x\ge1-\delta b\) even at equality. Indeed (1) at \(\theta=\xi\) gives in the limit \(h\le(5/2)(1+\xi-x)\) in the sense of a limit superior. The second inequality of (1) then contradicts (2).

For \(0<b\le5/6\), take \(R\) nearest to \(1/b\) among multiples of \(1/30\). Since \(R_{\min}=6/5\) is itself such a multiple, \(R\ge R_{\min}\). Set \(v=Rb,\ \rho=1/60\). Applying (5) to \(\mu/v\), multiplying by \(v^2\), and averaging over the outsiders lower bounds the left side of (4) by \(2vR|S|/m-v^2(R-\beta)\). This uses nonnegativity of each local weight and \(R|B|/m\ge v\). The excess of this lower bound over \(R\), divided by \(vR\), is
\[
 2(|S|/m-1)+\beta b-(v-1)^2/v,\qquad
 \frac{(v-1)^2}{vb}=\frac{(R-1/b)^2}{R}\le\frac{\rho^2}{R_{\min}} .
\]
Equation (4) at this fixed radius and \(e_0=o(1)\) give \(2(1-x)\ge(\beta-\rho^2/R_{\min})b=2\delta b\).

If \(x>q\) and \(t>s(1-x)\), choose \(s(1-x)<b<\min(t,1)\). Both ranges of \(b\) contradict this choice. If \(x=q\) and \(t>1\), use the first range at \(b=1\). This includes the endpoint \(x=1\) through the small-\(b\) argument. \(\square\)

The lifted Singer examples give the lower bound \((3+\sqrt5)/2\) on the optimal slope in Theorem 5. Together the two bounds place that slope in \([(3+\sqrt5)/2,216000/29243]\). [Lifted terminal pairs, Proposition 6](../upper-slope/NOTES.md)

For the limiting statement of Theorem 1, fix \(q<\kappa<1\). The accepted outer cover at fixed target density \(\kappa\), followed by the usual final refinement, gives \(\exp(o(m))\) terminal pairs, with \(o(m)\) final record size and \(O(m)\) vertices. Retain only pairs whose record plus independence number reaches \(\lceil\kappa m\rceil\). Each limit point then has \(x\ge\kappa\). Theorem 5 and compactness give \(\alpha(G)+\delta(|U|-\alpha(G))\le (1+o(1))m\) uniformly. The graph moment estimate and exact-size argument in §6 give probability \(\exp(-\Omega_\kappa(m))\) for a surviving target per pair and hence \(\limsup\ell(N)/\sqrt N\le\kappa/\sqrt q\). Let \(\kappa\downarrow q\). [Fixed-density outer cover and its application, §§1 and 4](../upper-slope/NOTES.md)

## 5. Finite width and the two refinements

Here \(m\ge m_0=2^b\). Fix \(\kappa=q+\gamma,\ k=\lceil\kappa m\rceil\) with \(\kappa+1/m_0\le9/10\). We only have to cover targets of size \(k\). Use \(C=33/32,\ A=19/10\). In this section \(x=|S|/m\) and \(t=(|U|-|S|)/m\) are finite quantities.

**Lemma 6.** For \(m\ge4096,\ q m\le k\le9m/10\) and \(p^3=24576\log(M)/m\le1\), the Sidon targets have a cover by at most \(M^{\lfloor2pm\rfloor+1}\) sets of size at most \(193m\).

*Proof.* Use the signed-displacement count and the disjoint triple supports of the preceding one-step lemma. For clarity, if \(\mathcal D\) is the set of positive differences of a target \(I\), each interval \([1-x',M-x']\) contains at least \(\binom{k}{2}-k/2\) of its signed differences. For \(a=\min(x'-1,M-x')\), differences above \(M-1-a\) use opposite end strips of length \(a\). If the strips contain \(i,j\) target points, their within-strip differences give at least \(\binom i2+\binom j2\ge ij-(i+j)/2\) distinct short differences. This accounts for the missing long differences.

Partition the sites into 16 cells by \(\lfloor16(x'-1)/M\rfloor\). Call \(x'\notin I\) exceptional if fewer than \(m/1024\) points of \(I-x'\) are signed differences. For \(n'\) exceptional sites in a cell, their translates of \(I\) with the signed differences removed each have size at least \(k-m/1024\). Two such translates intersect in at most one point by the Sidon property. Their common available universe has size at most \((1+1/16)M-k^2/2+k\) by the signed count. Cauchy–Schwarz on multiplicities bounds
\[
 n'^2(k-m/1024)^2\le ((1+1/16)M-k^2/2+k)(n'k+n'(n'-1)).
\]
If \(n'\ge12m\), this contradicts
\[
 (q-1/1024)^2>(1+1/16-q^2/2+1/4096)(1+9/120).
\]
There are fewer than \(192m\) exceptional sites. At each other site outside \(I\), at least \(m/1024\) target triples witness \(x'+c=a+b\). For each counted \(a\) the signed difference specifies \(b,c\). A given point occurs at most once in each of the first two summand roles and at most twice in the remaining role. Greedy selection therefore gives at least \(m/12288\) pairwise disjoint supports of size at most three. An independent \(p\)-sample \(T\) of \(I\) misses all the supports at a fixed site with probability at most \(M^{-2}\). By the union bound and \(\mathbb P(|T|>2pm)\le1/2\), one sample of size at most \(2pm\) excludes all such sites from \(\{x':T\cup\{x'\}\text{ is Sidon}\}\). This set contains \(I\) and has size at most \(193m\). Counting samples proves the lemma. [Signed count and support argument, Lemma 3](../upper-slope-threshold/NOTES.md)

**First refinement.** Run the ordinary five rules on these containers at level \(L_1\). They give a record \(F_1\subset I\) of size at most \(f_1m\), \(f_1=12\cdot193/L_1\), with \(S=I\setminus F_1\) independent in the output. Assume \(L_1^2\le2m_0\) and \(\kappa-f_1\ge43/50\). If at least \(m\) outsiders to \(S\) remain, take \(n'=\lceil m\rceil\) of them. Then \(n'\le Cm\) and \(|S|+n'\le2m\). In the incidence-by-incidence packing lemma the seed has \(J=2\) for its ordered sum and nonzero difference multiplicities, and \(V=0\). The induced vertex set has at most \(Q_4=2mL_1^3\) edge-free additive quadruples and \(P_3=18m^{3/2}\sqrt{L_1}\) ordered three-term progressions, by the termination and energy bounds for the ordinary first pass. The lemma with parameter \(K_0=2,\ H=3\sqrt m\) gives
\[
 e_0\le E_1=\frac{32C^2}{3\sqrt{m_0}}
 +2CL_1(601/m_0+6/\sqrt{m_0})+96\cdot18\sqrt{L_1/m_0}
 +(400L_1^3+1)/m_0.
\]
All rows check \(E_1<\xi^2\). The case \(x\ge43/50,\ b'\ge1\) of (2) is impossible. Thus \(F_1\cup U_1\) has size less than \(k+m\le Am\). Keep the outputs of this size. The whole set \(F_1\cup U_1\) is the next input. [Ordinary record bound and induced-subset estimates, §3](../upper-slope-threshold/NOTES.md)

**Final refinement.** Run the five rules with the thresholds of Lemma 5 of the preceding threshold paper at a fixed \(L\ge1024\). Write \(u=|U|/m\). If \(u\ge l\), that lemma bounds the final record fraction by
\[
 f_l=\frac{d_1+e_1/8+z_1/1024}{L},\qquad d_1=A-l,\quad e_1=3d_1+l/2,\quad
 z_1=24d_1+8l/3+(2+2/L)e_1 .
\]
In particular \(f_0<3/L\). Take \(S\) maximum independent and retain only outputs with \(|S|+|F|\ge k\). For all rows \(\kappa-3/L\ge17/20\), so \(u\ge17/20\) and we use \(f=f_{17/20}\). For \(1024L^2\le Am_0\) the same lemma gives
\[
 J=32L^2+8L,\qquad Q_4=1024AmL^3,\qquad V\le4Q_4,\qquad
 P_3\le17m^{3/2}\sqrt L .
\]
The progression constant uses \(39A^3<17^2\). [Rules, record and multiplicity proof, Lemma 5](../upper-slope-threshold/NOTES.md)

**Lemma 7.** At each row of §6 every retained terminal pair satisfies \(x+\delta t<1+\eta\).

*Proof.* Each row has \(\kappa-f\ge q+\eta\), \(0<\eta\le1/32\), and
\[
 \omega=A(1+8\cdot1024L^3)/m_0\le\eta^2/4 .
\]
The unweighted seed window inequality at \(\eta M/2\) gives \(x^2\le(1+\eta/2)(1+2\omega/\eta)\le(1+\eta/2)^2\). Thus \(x\le1+\eta/2\le C\). Suppose \(t\ge b'':=(1-x+\eta)/\delta\). We have \(\eta/(2\delta)\le b''\le1\). Select \(n'=\lceil b''m\rceil\) outsiders.

For \(b''\ge5/6\) use \(R=1\) only for the packing parameters. For \(b''<5/6\) choose the certified radius nearest \(1/b''\) as in §4. In both cases \(1\le R\le R_* = 2\delta/\eta+\rho\) and \(n'\le Cm/R\). In the grid case this uses \(128R_*\le m_0\) and \(1+\rho+1/128<C\).

For reference the incidence loss of the accepted packing lemma is
\[
 D\le2K_0^2(n')^2J/H+n'L(1+300J+2H)+48P_3+100Q_4 ,
 \qquad H^2\ge K_0 n'J/(K_0-1).
\]
Use \(K_0=16,\ H=6L\sqrt{m/R}\). The hypotheses follow from \(128R\le m\), \(L\ge1024\) and \((16/15)CJ\le36L^2\). Substitution into \(R e_0=R(|S|+2V+2D)/M\) gives
\[
\begin{aligned}
 Re_0&\le U_0/\sqrt R+U_1+U_2 R,\\
 U_0&=(1024 C^2J/(6L)+24CL^2)/\sqrt{m_0},\\
 U_1&=2CL(1+300J)/m_0,\\
 U_2&=96\cdot17\sqrt{L/m_0}+(208\cdot1024 A L^3+C)/m_0 .
\end{aligned}                                                               \tag{7}
\]
Indeed the multiply-assigned and \(2H\) terms give the two terms of \(U_0\), and \(2V+200Q_4\le208Q_4\). Each upper bound improves with \(m\) for fixed levels. These are the packing estimates of the preceding threshold proof before multiplication by the kernel peak. [Incidence bound and substitution, Lemmas 4 and 6](../upper-slope-threshold/NOTES.md)

At \(R=1\) the checker gives \(U_0+U_1+U_2<\xi^2\). Since \(x=1+\eta-\delta b''\) and \(n'/m\ge b''\), (2) excludes the entire large-\(b''\) case. In the other case put \(v=Rb''\). By (4) the error above \(R\), divided by \(R\), is at most
\[
 W_0(U_0/\sqrt{6/5}+U_1+U_2 R_*)<2(1-\rho)\eta .
\]
But the grid lower bound from §4 exceeds \(R\) by at least
\(vR[2(x-1)+2\delta b'']=2vR\eta\), and \(v\ge1-\rho\). This contradiction proves the lemma. \(\square\)

## 6. Deletion and exact host size

The parameters used in §5 and the resulting finite comparisons are as follows. Here \(m_0=2^b\), and the table entries for \(\eta,\gamma\) are exact decimals.

| \(b\) | \(L_1\) | \(L\) | \(\eta\) | \(\gamma\) | \(c\) |
|---:|---:|---:|---:|---:|---:|
| 107 | \(17\cdot2^{24}\) | \(2^{17}\) | .00107 | .0094 | .94 |
| 116 | \(17\cdot2^{27}\) | \(31\cdot2^{14}\) | .00071 | .0047 | .935 |
| 136 | \(27\cdot2^{33}\) | \(17\cdot2^{19}\) | .000213 | .001065 | .931 |
| 166 | \(27\cdot2^{43}\) | \(9\cdot2^{26}\) | .0000298 | .000141 | .93 |
| 182 | \(17\cdot2^{49}\) | \(11\cdot2^{29}\) | .0000112 | .000049 | .9299 |
| 226 | \(27\cdot2^{63}\) | \(5\cdot2^{39}\) | .000000575 | .0000026 | .92985 |

Retain each site of \([M]\) independently with probability \(q\). Let \(X\) be the independence number of one surviving graph. For \(y\ge1\), put \(A_y=1+q(y-1)\) and \(B_y=1+(1-\delta^2)(y-1)\). The graph moment bound gives
\[
 \mathbb E y^X\le A_y^{m(x-t)} B_y^{mt}
 \le A_y^{m(x+\delta t)}\le A_y^{m(1+\eta)}.
\]
The middle inequality follows from \(q(1+\delta)=1-\delta^2\) and Bernoulli's inequality. For \(v\ge0\), the function \(\log A_{\exp v}\) starts at zero with slope \(q\). Its second derivative is \(p_v(1-p_v)\le q\delta\), since \(p_v=q e^v/A_{\exp v}\ge q>1/2\). A surviving target in this pair requires \(X\ge m(\kappa-f)\). Markov's inequality at \(v=z/[q\delta(1+\eta)]\), \(z=\kappa-f-q(1+\eta)>0\), gives probability at most \(\exp(-mD_{\rm tail})\) with \(D_{\rm tail}=z^2/[2q\delta(1+\eta)]\). This also gives the exponential tail used in §4 when \(\eta,f=o(1)\) and \(\kappa>q\) is fixed. [Graph moment lemma, §5](../upper-threshold/NOTES.md)

Both refinement records determine their outputs by deterministic replay. For at most \(fm\) recorded points in at most \(Am\) sites, weighting a subset by \((f/A)^{\#\text{points}}\) bounds the normalized log count by \(f(1+\log(A/f))\). Combining both records, the first cover, and a factor \(M+1\) gives normalized log count at most
\[
 (2p+1/m)\,2\log m+ f_1(1+\log(L_1/12))
 + f(1+\log(A/f))+(2\log m+\log2)/m .
\]
The last term uses \(M+1\le2M\). Both terms depending on \(m\) decrease from \(m_0\) onward, since \(p=(49152\log m/m)^{1/3}\) and \(\log m_0>5\). The checker verifies that the count at \(m_0\) is strictly smaller than \(D_{\rm tail}\), that \(\kappa^2\le c^2 q\), and all the earlier width and domain tests. It uses the accepted rational logarithm and outward root bounds. [Finite checker](check.py) · [Logarithm and root arithmetic](../upper-slope-threshold/check.py)

For \(N\ge\lceil q m_0^2\rceil\), take \(M=\lfloor N/q\rfloor\). Then \(m\ge m_0,\ N\le M\le2N\), and \(N<(M+1)q<N+1\). Thus \(N\) is a binomial mode, of probability at least \(1/(M+1)\). The union probability for any surviving target is strictly smaller. Some host therefore has exactly \(N\) sites and maximum Sidon size at most \(\lceil\kappa m\rceil-1<\kappa m\le c\sqrt N\). This finishes Theorem 1.

## Reproduction and sources

Run from the repository root with Python 3.10+ and NumPy.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-slope2/certificate.py
python3 -B experiments/erdos530/upper-slope2/check.py
scripts/check.sh
~~~

The first command checks (5) and the extensible cases with integer arithmetic. The second checks (2), all six finite rows, the limiting fraction and small examples of an isometry group and its paired rounding phases. Broader literature and priority could not be checked offline.

Phal and Gemini give the fingerprint and random-host upper-bound argument. Bailleul and Riblet prove the lower coefficient \(1/(3\sqrt3)\). The October 2026 sidon-palomar report gives the earliest proof of \(2/(3\sqrt3)\) in the available sources, followed by Park's independent proof. [Phal and Gemini, §§3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
