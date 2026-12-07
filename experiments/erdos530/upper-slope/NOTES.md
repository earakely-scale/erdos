# Endpoint weights and outer containers for Erdős #530

Let \(\ell(N)\) be the minimum, over \(N\)-element sets of reals, of the largest size of a Sidon subset. A Sidon set has distinct sums for distinct unordered pairs, including doubles. Write \([M]=\{1,\ldots,M\}\) and \(m=\sqrt M\).

**Theorem 1.** Let \(s=256000/31099<33/4\) and \(q=1-1/s=224901/256000\). Then
\[
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}\le\sqrt q<0.93729373.
\]
For every row below and every integer \(N\ge 2^b\), there is an \(N\)-element subset of \([2N]\) whose Sidon subsets all have size strictly less than \(c\sqrt N\).

| \(b\) | \(c\) |
|---:|---:|
| 384 | 0.95 |
| 448 | 0.94 |
| 512 | 0.938 |
| 768 | 0.9373 |

The previous limiting coefficient was \(\sqrt{23/25}\). A difference graph followed by a quadruple refinement gives a subexponential outer cover for every fixed positive target density. In the terminal graph, we transfer weight between the two representations of a repeated distance according to the positions of their outside vertices. The resulting inequality is \(x+t/s\le1\) for \(x\ge q\), where \(x\) is the normalized independence number and \(t\) the normalized vertex cover number. Section 6 gives a family forcing \(s\ge(3+\sqrt5)/2\) for a general terminal-pair inequality of this form. The optimal slope between these bounds is open.

These are paper proofs with exact integer and rational checks. The existing Lean theorem gives \(74/75\) for \(N\ge2^{512}\). [Previous slope, Theorem 1](../upper-deletion-sharper/NOTES.md) · [Previous finite thresholds](../upper-sharper-threshold/NOTES.md) · [Lean theorem](../../../ErdosSwarm/Erdos530Gap75/Main512.lean)

## 1. The outer covering

**Theorem 2.** For every fixed \(0<c\le1\), there are \(\exp(o(m))\) subsets of \([M]\), each of size at most \((2/c+o(1))m\), covering every Sidon set of size at least \(\lceil cm\rceil\). For \(c=4/5\) we will use the finite row of size at most \(4m\) below. It also covers the target density \(q\) in Theorem 1.

*First reduction.* Fix a Sidon target \(I\) and choose \(h=\lceil m^{7/8}\rceil\) points \(T\subset I\). For fixed \(c>0\) this is possible for all sufficiently large \(m\). On \([M]\setminus T\) join two points when their positive difference occurs inside \(T\). Then \(I\setminus T\) is independent. If \(U\) has \(u\) vertices, count ordered collisions of the sums in \(T+U\). The diagonal gives \(hu\). Each edge of the graph on \(U\) gives two more collisions, since the nonzero signed differences of \(T\) have unique representations. Cauchy–Schwarz on at most \(2M\) sums gives
\[
 hu+2e(U)\ge h^2u^2/(2M).
\]
While \(u\ge4M/h\), query a vertex of maximum degree, with a fixed tie order. A negative answer removes it. A positive answer records it and removes it and its neighbors. At a positive answer the size shrinks by a factor at most \(1-h^2/(4M)\), by the average degree bound. Before the last such answer there is at least one vertex, so at most \(1+(4M/h^2)\log M\) vertices are recorded. The chosen set \(T\), the recorded vertices and the final remainder form a container containing \(I\). Given \(T\) and the recorded set, the deterministic queries can be replayed. For \(h\le2m^{7/8}\) the record size beyond \(T\) is at most \(y_0=1+4m^{1/4}\log M\). Hence the number of first containers is at most \(M^{h+\lfloor y_0\rfloor+1}\) and their size is at most
\[
                 h+y_0+4M/h\le 6m^{9/8}.
\]
This is the only stage that starts on all of \([M]\).

*Second reduction.* Apply the five-rule refinement to a first container of size \(n\le n_0=6m^{9/8}\), at level \(L_1=\lceil m^{1/4}\rceil\). Its record \(F\) lies in \(I\), has size at most \(12n/L_1\), and determines the terminal graph \(G\) on \(U\). The target lies in \(F\cup U\), with \(I\setminus F\) independent in \(G\). In particular \(f_1=72m^{-1/8}\) bounds \(|F|/m\). These bounds use the actual initial size \(n\) and apply also when \(n/m\) grows. [Refinement rules and insertion bounds, §1](../upper-canonical-deletion/NOTES.md) · [Record and multiplicity bounds, §1](../upper-sharper-threshold/NOTES.md)

Here and below let \(Q_4=n_0L^3\) bound the number of edge-free additive quadruples, and let \(P\) bound the number of ordered triples \(v+w=2a\) on all of \(U\). An additive quadruple uses four distinct points. We may take \(P=\sqrt{39}\,n_0^{3/2}\sqrt L\) if \(n_0\ge L^2\), \(L\ge3\). Indeed at termination the maximum graph degree is below \(L\). The active quadruple and stored triple degree bounds give at most \(n_0L^3/4+2n_0L^2\le Q_4\) edge-free quadruples. There are at most \(n_0 L/2\) graph edges, each in at most \(3n_0\) quadruples. The energy count in the cited proof is at most \(2n_0^2+4n_0+12(Q_4+3n_0^2L/2)\le39n_0^2L\), since \(L^2\le n_0\). Cauchy–Schwarz on sums \(2a\) gives \(P\). In an independent \(S\) the excess \(V_S=\sum_{d>0}(r_S(d)-1)_+\), where \(r_S(d)\) counts positive differences, is at most \(4Q_4\). Its ordered sum and nonzero difference multiplicities are bounded by \(J=3L^2\). For actual Sidon \(S\) use \(J=2\). [Quadruple, energy and excess counts, §2](../upper-deletion-sharper/NOTES.md) · [Local multiplicity bound](../upper-sharper-threshold/NOTES.md)

We use the distance packing lemma. For \(B'\subseteq U\setminus S\) of size \(b'\), choose \(H\ge1\) with \(2b'J\le H^2\). From \(B'\times S\) discard at most
\[
 D=8(b')^2J|S|/H^2+
       b'L(1+300J+8H)+48P+100Q_4.                                  \tag{1}
\]
The remaining distances avoid those in \(S\), and each occurs at most twice. The proof of (1) uses the stated bounds on the counts, so it applies with the indicated \(n_0\). [Distance packing lemma, §3](../upper-deletion-sharper/NOTES.md)

For Theorem 2 choose \(S\subseteq I\setminus F\) of size \(\lceil cm\rceil-|F|=(c+o(1))m\). With \(H=m^{5/8}\) and \(b'=O_c(m)\), (1) gives \(D=o(m^2)\). Indeed \(Q_4\le48m^{15/8}\), \(P\le160m^{29/16}\), and \(L_1H/m=O(m^{-1/8})\). Since \(S\) is Sidon, exactly \(\binom{|S|}{2}\) positive distances are occupied. Thus
\[
                  b'|S|\le 2\big(M-1-\tbinom{|S|}{2}\big)+D.       \tag{2}
\]
If \(|U\setminus S|\ge(2/c-c+\epsilon)m\) along a subsequence for some \(\epsilon>0\), choose \(b'=\lceil(2/c-c+\epsilon)m\rceil\) there. Dividing (2) by \(m^2\) gives \(2-c^2+c\epsilon\le2-c^2\). This proves the size bound on \(F\cup U\), uniformly over targets. Take all outputs of size within the bound. Per first container there are at most \(M^{\lfloor f_1m\rfloor+1}\) records, so the logarithm of the total count is \(o(m)\).

*Finite row.* Take \(c=4/5\) and the same choice of \(S\). Whenever \(f_1\le1/20\) and \(m\ge5\), we have \(3m/4\le|S|\le m\) and \(|F|+|S|=\lceil4m/5\rceil\le m\). If there are at least \(3m\) outsiders, take \(b'=\lceil3m\rceil\le4m\). The heavy-map condition follows from \(16m\le m^{5/4}\). With \(w=m^{1/16}\), (1) gives
\[
 D/m^2\le 256w^{-4}+8(601w^{-12}+8w^{-2})+
                     7680w^{-3}+4800w^{-2}<1/4.                      \tag{3}
\]
The final inequality is checked in §5 throughout each finite row. But \(b'|S|\ge9m^2/4\), contradicting (2). Hence \(|F\cup U|<4m\). The outputs with this size bound are the outer containers for the final refinement. They also work for targets larger than the chosen seed because the queries followed the entire target. The one-step obstruction for even seeds concerns containers of the form \(C_1(T)\). The two reductions above use graph constraints. [One-step obstruction, §6](../upper-large-deficit/NOTES.md)

## 2. Reassigning weight at a repeated distance

The proof of (1) gives more than a bound of two. For each remaining outsider \(x'\), there is at most one distinguished integer isometry \(g_{x'}\) sending \(x'\) into \(S\). If two surviving incidences \((x',a),(y',c)\) have the same distance, then
\[
 g_{x'}(a)=y',\quad g_{x'}(x')=c,\qquad
 g_{y'}(c)=x',\quad g_{y'}(y')=a .
\]
Indeed the packing proof closes the heavy maps under inversion and discards outsiders lying in two listed images of \(S\). For a surviving comparison its crossed edge gives a listed isometry sending \((x',a)\) to \((c,y')\). The inverse is listed for the reverse comparison. Outsiders that lost all incidences may be assigned no map. [Heavy maps and surviving comparisons, proof of (7)](../upper-deletion-sharper/NOTES.md)

Use scaled coordinates \(y_a=R(a-1/2)/M\) and the measure \(\mu=(R/m)\sum_{a\in S}\delta_{y_a}\). Let \(W\) be even, nonnegative, nonincreasing on the positive axis and of integral one. Let \(V\) be even with \(0\le V\le W\), and let \(p_R\) take values in \([0,1]\) and vanish outside \([0,R]\). For the isometry \(g\) induced in scaled coordinates, set
\[
 L_{y,g}(z)=W(z-y)+V(z-y)\,[p_R(y)-p_R(g(z))].                  \tag{4}
\]
With no map, set the last \(p_R(g(z))\) to zero. Write \(E_W(\mu)=\iint W(z-z')\,d\mu(z)d\mu(z')\).

**Lemma 3.** With the hypotheses of (1),
\[
 E_W(\mu)+\frac Rm\sum_{x'\in B'}\int L_{y_{x'},g_{x'}}\,d\mu
 \le R+\frac{R^2W(0)}{m^2}(2D+2V_S+|S|).                          \tag{5}
\]

*Proof.* A single surviving incidence at distance \(d\) uses at most \(2W(Rd/M)\). At a repeated distance the two changes to its weight are opposite, because the other outsider in each change is the first outsider in the other incidence. The total is exactly \(2W(Rd/M)\). The seed contributes both orders of its distinct positive differences, which the surviving incidences avoid. Together they use at most \(2\sum_{d\ge1} W(Rd/M)\le M/R\), by right rectangles. Restoring the seed multiplicities and its diagonal costs at most \((2V_S+|S|)W(0)\). Restoring the discarded incidences costs at most \(2DW(0)\). Multiply by \(R^2/m^2\) to obtain (5). \(\square\)

## 3. A grid certificate for all isometries

The following constants specify the certificate. Write \(d=320\), \(k=186\), \(e=82\), \(b=79\), \(a=5/16\), and \(\beta=243/1000\). At grid displacements \(j/d\) put
\[
 K_j=a{\bf1}_{j=0}+(1-a)(k-|j|)_+/k^2,\qquad
 B_j=(1-a)\min\{b,(k-|j|)_+\}/k^2.
\]
Define \(W(j/d)=dK_j\), \(V(j/d)=dB_j\) and interpolate linearly. Thus \(W\) is a mixture of two normalized tents of widths \(1/d\) and \(k/d\). Its integral is one, \(0\le V\le W\), and \(W(0)=d(a+(1-a)/k)\). On \([0,R]\) take
\[
 p_R(y)=\big(1-d\min(y,R-y)/e\big)_+^2
\]
and extend it by zero.

**Lemma 4.** For \(R=n/d\ge1\) with \(n\) divisible by four, any nonnegative finite atomic measure \(\mu\) on \([0,R]\), any \(y\in[0,R]\), and any isometry \(g(z)=\pm z+c\) or absent map,
\[
                    E_W(\mu)+\int L_{y,g}\,d\mu
                 \ge 2\mu([0,R])-R+\beta .                         \tag{6}
\]

*Rounding.* Use the same uniform \(v\in[0,1)\) to send each coordinate \(u\), including the center, to node \(\lfloor du+v\rfloor\). The difference of two rounded indices realizes the two adjacent integers with the linear interpolation probabilities. Thus both kernels at the physical difference equal their expected values after rounding. In this identity keep the factors \(p_R(y),p_R(g(z))\) at their original coordinates. This is valid term by term even when several atoms enter the same grid node.

By reflection take the rounded center \(i\le n/2\). Reflection of the node labels also reflects the original coordinates and leaves each node's preimages in a common interval of width one in mesh units, allowing closed endpoints. The center weight is at least \(h_i=(e-i-1)_+^2/e^2\). There is also a common integer \(l\) such that the weight at each transformed seed point at node \(j\) is at most \(H_{j+l}/e^2\). To see this, compose \(g\) with \(t\mapsto R-t\) when necessary, using symmetry of \(p_R\) including outside the interval, so the transformed coordinate increases with \(z\). Scaled preimages of node \(j\) lie in \([j-v,j+1-v]\), or its translated version after reflection. After applying this translation and \(g\), they lie in \([j+l,j+l+2]\) for a common integer \(l\). On such a cell the largest value of \(e^2p_R\) is bounded by
\[
 H_u=P_u+P_{n-u-2},\qquad
 P_u=\begin{cases}\min(e,e-u)^2&-2\le u<e,\\0&\text{otherwise.}\end{cases}  \tag{7}
\]
The supports are disjoint. The missing-map case has zero penalty.

*Quadratic inequality.* With \(z_j\) equal to \(d\) times the mass rounded to node \(j\), write \(K=(K_{j-j'})_{0\le j,j'\le n}\). We have \(K\succeq a\,\mathrm{Id}\) because \((k-|j-j'|)_+\) counts the common length-\(k\) integer windows covering the two nodes. For a block of centers \([u,v']\) and each node \(j\), let \(K_j^-\) and \(B_j^-\) denote the kernel minima over that block, and \(B_j^+\) the transfer-kernel maximum. Monotonicity gives the minima from the farther endpoint and the maximum from the nearest point of the block. Put \(h=h_{v'}\). The verifier supplies nonnegative charges \(c_j\) such that
\[
 (Kc)_j+\tfrac d2(K_j^-+hB_j^-)\ge1.                              \tag{8}
\]
Expand \((z-c)^TK(z-c)\ge a\sum_j(z_j-c_j)^2\). After multiplying the rounded left side of (6) by \(d\), the positive local terms and (8) give at least \(2\sum_j z_j-c^TKc+a\sum_j(z_j-c_j)^2\), before the penalty for the transformed seed points. For a fixed shift put \(v_j=B_j^+H_{j+l}/e^2\). The penalty is at most \(d\sum_j v_jz_j\). Completing each scalar square pays this penalty at a cost at most \(d\sum_j v_j c_j+d^2\sum_jv_j^2/(4a)\). Therefore it suffices to certify
\[
 \frac{c^TKc}{d}
   +\max_{l\in\mathbb Z}\left(\sum_jv_jc_j+
                          \frac{d}{4a}\sum_jv_j^2\right)
                    \le n/d-\beta .                                \tag{9}
\]
This establishes the rounded inequality for each rounding phase and then (6) by expectation.

*Exact verification.* Nodes have charge unit \(2^{-16}\). Two length-\(k\) box sums apply the broad tent exactly. Forty projected iterations propose charges, and a final upward diagonal correction enforces (8). The checker verifies (8) on the resulting integer charges. For (9) it convolves \(B_j^+ c_j\) with the two short pulses in (7) and \((B_j^+)^2\) with their squares. The separation of the two pulse starts is \(n+3-(e+2)\) nodes. Adding the two contributions at the same offset checks every possible translation. Both prices are rounded upward to units of \(2^{-24}\) before addition. The denominator of each scaled integer division is rounded down, preserving that upper bound. The code checks limits for signed 64-bit products and sums and accumulates the energy in Python integers across short slices.

Clip both arm lengths \(i,n-i\) at \(C=10k\), and reflect to put the shorter one on the left. For lengths with both arms at most \(C\), test every reflected center at each length divisible by four and at least \(d\). At every clipped pair with an arm of length \(C\), including lengths outside this progression, test the individual center with a cut at the midpoint of each such arm. The code verifies that the charges within \(k\) nodes on each side of a cut are one and both local kernels vanish there. Inserting any number of unit-charge nodes at the cut preserves all old potentials and gives each inserted node potential one, since \(\sum_jK_j=1\). Thus \(c^TKc\) and \(n\) increase by the same number. The positive center weight is unchanged because a clipped arm exceeds \(e+1\). All nonzero \(B_j^+\) stay together on one side of each cut. At these lengths the two pulses in (7) cannot both meet this support in any translation, since \(C>2k+2e+3\). Increasing their separation preserves the maximum in (9). The verifier covered 426,981 reflected arm pairs at the required lengths, using 40,380 witnesses including 1,861 extensible cases. [Integer certificate](grid.py)

## 4. The slope of a terminal pair

**Theorem 5.** Start the five-rule refinement on any container of size at most \(Am\) for fixed \(A\), with \(L=\lceil m^{1/8}\rceil\). For a subsequential limit
\[
 x=\lim\alpha(G)/m,\qquad t=\lim(|U|-\alpha(G))/m,
\]
one has \(x\le1\), and \(x+t/s\le1\) whenever \(x\ge q\). The same conclusion holds at the earlier level \(L\asymp m^{1/16}\).

*Proof.* Use a maximum independent set \(S\) in each terminal graph. The seed window bound gives
\[
 \frac{|S|^2}{M+D_0}\le1+\frac{|S|+2V_S}{D_0}
\]
for every \(D_0>0\). Here \(V_S=O(mL^3)=o(m^2)\). Taking \(D_0=\epsilon M\) and then \(\epsilon\downarrow0\) gives \(x\le1\). For any \(O(m)\) chosen outsiders, (1) is \(o(m^2)\) with \(H=m^{3/4}\). Indeed \(J=O(m^{1/4})\), \(Q_4=O(m^{11/8})\), \(P=O(m^{25/16})\), \(mJ/H^2=o(1)\) and \(LH/m=o(1)\). The heavy-map condition holds eventually. These estimates persist at the smaller level. Thus the error in (5) tends to zero for fixed \(R\). [Seed window inequality (5)](../upper-deletion-sharper/NOTES.md)

Write \(\rho=1/160\), half the spacing of the certified radii, so \(2/s=\beta-\rho^2\). For any \(0<b< t\) with \(b\le1\), take \(\lceil bm\rceil\) outsiders. Choose \(R\) as the nearest multiple of \(1/80\) to \(1/b\), with either choice at a tie. Then \(R\ge1\), and \(v=Rb\) satisfies \(|v-1|\le\rho b\). Apply (6) to \(\mu/v\) and multiply by \(v^2\). Because (4) is nonnegative and \(R|B'|/m\ge v\), averaging the resulting bound in (5) gives in the limit
\[
 R\ge 2vRx-v^2(R-\beta),\qquad
 2(1-x)\ge \beta b-\frac{(v-1)^2}{v}.
\]
In particular,
\[
 \frac{(v-1)^2}{v b}=\frac{(R-1/b)^2}{R}\le\rho^2.                 \tag{10}
\]
Scaling the measure in the quadratic certificate makes the loss from rounding the radius quadratic.

If \(t>1\), use \(b=R=1\) to get \(2(1-x)\ge\beta\). This excludes \(x\ge q\) because \(2(1-q)=\beta-\rho^2\). For \(0<t\le1\) take \(b\uparrow t\) in (10) to obtain \(2(1-x)\ge(\beta-\rho^2)t\). The case \(t=0\) follows from \(x\le1\). \(\square\)

For the limiting assertion in Theorem 1, fix \(q<\kappa<1\) and cover targets of size \(\lceil\kappa m\rceil\) by Theorem 2 and one final refinement. Its record size and the logarithm of the total number of pairs are \(o(m)\). Retain pairs with \(\alpha(G)+|F|\ge\lceil\kappa m\rceil\). All their limit points satisfy \(x\ge\kappa\), so Theorem 5 gives \(x+(1-q)t\le1\). The parameters are bounded by the fixed outer size, hence the inequality with an \(o(1)\) error is uniform over retained pairs. After retaining sites with probability \(q\), the graph moment bound of §5 gives an exponentially small probability of a surviving target in each retained pair, since \(\kappa>q\). The subexponential union bound and the exact-size calculation in §5 then give \(\limsup\ell(N)/\sqrt N\le\kappa/\sqrt q\). Let \(\kappa\downarrow q\).

## 5. Finite thresholds

Put \(\delta=1/s=1-q\). At each row of the following table take \(m\ge m_0=2^{b_0}\), \(\eta=\gamma/4\), \(\kappa=q+\gamma\), and \(k_0=\lceil\kappa m\rceil\). Use the \(4m\) outer row of §1. Run a fresh refinement of that container at \(L=\lceil m^{1/8}\rceil\), and let \(f=48m^{-1/8}\) bound its record fraction. Retain pairs with \(\alpha(G)+|F|\ge k_0\). For the finite calculations set \(x=\alpha(G)/m\) and \(t=|U|/m-x\).

| \(b_0\) | \(\gamma\) | \(c\) | maximum incidence error / allowance | log count / tail rate |
|---:|---:|---:|---:|---:|
| 192 | 0.011 | 0.95 | < 0.071 | < 0.633 |
| 224 | 0.0025 | 0.94 | < 0.020 | < 0.887 |
| 256 | 0.00065 | 0.938 | < 0.005 | < 0.933 |
| 384 | 0.0000058 | 0.9373 | < 0.001 | < 0.266 |

**Finite width.** A maximum independent \(S\) satisfies \(x\ge\kappa-f\ge q+\eta\). At \(D_0=\eta M/2\), the seed window bound and \(|S|+2V_S\le4m(1+8L^3)\) give
\[
 x^2\le (1+\eta/2)\left(1+\frac{8(1+8L^3)}{\eta m}\right)
                  \le(1+\eta/2)^2 .
\]
In the last inequality we check \(4(1+8L^3)/m\le4/m+256m^{-5/8}\le\eta^2/4\). Thus \(|S|\le2m\) and \(\lambda=1-x+\eta\) satisfies \(\eta/2\le\lambda\le1/s\). Suppose \(t\ge s\lambda\). Use \(b=s\lambda\), the radius \(R\) nearest to \(1/b\) as in §4, and \(v=Rb\). We have \(1\le R\le R_*=2/(s\eta)+\rho\), \(v\ge1-\rho\) and \(|B'|=\lceil bm\rceil\le2m/R\), the last since \(v\le1+\rho\) and \(m\ge2R_*\).

For \(H=m^{3/4}\), \(2|B'|J\le H^2\) follows from \(J\le12m^{1/4}\) and \(48\le m^{1/4}\). Now \(Q_4\le32m^{11/8}\) and \(P\le80m^{25/16}\). Substituting (1) in the error of (5), first using \(|B'|\le2m/R\), bounds it by
\[
 W(0)\left[128mJ/H^2+\frac{4RL}{m}(1+300J+8H)
                  +\frac{R^2}{m^2}(96P+208Q_4+2m)\right].
\]
Hence with \(w=m^{1/16}\) an upper bound is
\[
 E(R)=W(0)\left[1536w^{-4}
 +8R(w^{-14}+3600w^{-10}+8w^{-2})
 +R^2(7680w^{-7}+6656w^{-10}+2w^{-16})\right].                    \tag{11}
\]
Each row satisfies \(E(R)<2\eta(1-\rho)R\) at both \(1\) and \(R_*\), so also throughout by convexity of the difference. On the other hand, (6) applied to \(\mu/v\) gives the lower bound from §4 on the left of (5). Its excess above \(R\), divided by \(vR\), is
\[
 \beta b-2(1-x)-(v-1)^2/v
 \ge (\beta-\rho^2)b-2(1-x)=2\eta .
\]
This contradicts (11). Every retained pair consequently satisfies \(x+\delta t<1+\eta\).

**Deletion.** Retain each element of \([M]\) independently with probability \(q\). Write \(X\) for the independence number of the surviving graph of one retained pair, \(\alpha=mx\), and \(T=mt\). For \(y\ge1\) let \(A_y=1+q(y-1)\), \(B_y=1+(1-\delta^2)(y-1)\). The accepted graph moment lemma gives
\[
 \mathbb E y^X\le A_y^{\alpha-T} B_y^T
       \le A_y^{\alpha+\delta T}\le A_y^{(1+\eta)m}.
\]
The middle step uses \(q(1+\delta)=1-\delta^2\) and Bernoulli's inequality. For \(u\ge0\), the logarithm of \(A_{\exp u}\) has derivative \(p_u=q\exp(u)/A_{\exp u}\) and second derivative \(p_u(1-p_u)\le q\delta\), since \(p_u\ge q>1/2\). With \(z=\kappa-f-q(1+\eta)\ge\gamma/2\), Markov's inequality at \(u=z/[q\delta(1+\eta)]\) bounds the probability of \(X\ge (\kappa-f)m\) by \(\exp(-mD_*)\), where
\[
 D_*=z^2/[2q\delta(1+\eta)].
\]
A surviving target in this pair requires that event. The same calculation with an \(o(1)\) error in the width and \(f=o(1)\) is the exponential tail used in §4. [Graph moment lemma, §5](../upper-threshold/NOTES.md) · [Deletion tail, §4](../upper-sharper-threshold/NOTES.md)

**Counting records.** The number of possible first seeds \(T\) is at most \((\mathrm e M/h)^h\). The logarithm divided by \(m\) is at most \(2m^{-1/8}(1+(9/8)\log m)\). The graph queries in §1 use at most \(M^{\lfloor y_0\rfloor+1}\) records. For either five-rule refinement on \(n'\) points at level \(L'\), the logarithm of its output count is at most \((12n'/L')(1+\log(L'/12))\). This follows by weighting the binomial sum over the record by \(12/L'\). For the first refinement use \(f_1\) and \(\log(L_1/12)\le(1/4)\log m\), and for the final refinement use \(f\) and \(\log(L/12)\le(1/8)\log m\). With \(\log(M+1)\le2\log M\), the normalized log of \((M+1)\) times the total number of pairs is at most
\[
 K(m)=m^{-1/8}\big(122+(105/4)\log m\big)
            +(4/m+4m^{-3/4}\log M)\log M <D_* .                     \tag{12}
\]
Use \(\log 2<7/10\) to evaluate this at each \(m_0\). Every term of (12) decreases throughout these ranges, as seen by differentiation. The seed-size bound in §1, (3), the window bound and (11) also improve with \(m\), while \(D_*\) increases as \(f\) decreases. The checker verifies all endpoint inequalities and \(\kappa^2\le c^2q\) using fractions. [Rational checks](check.py)

For integer \(N\ge2^{2b_0}\) choose \(M=\lfloor N/q\rfloor\). Then \(m\ge m_0\), \(N\le M\le2N\), and \(N<(M+1)q<N+1\). Thus \(N\) is a mode of the binomial survivor count and its probability is at least \(1/(M+1)\). By (12) the probability of any surviving target of size \(k_0\) is smaller. Some \(N\)-element host has largest Sidon subset of size at most \(k_0-1<\kappa m\le c\sqrt N\). This proves all four rows.

## 6. A lower bound on the slope

**Proposition 6.** For every fixed \(0<a<1\) there are initial containers of size \(O_a(m)\) and Sidon targets for which the five-rule terminal pairs have \((x,|U|/m)\to(a,1/a)\). This holds whenever \(L\to\infty\) and \(L^2=o(m)\). In particular, a bound \(x+t/s'\le1\) on all terminal limits with \(x\ge1-1/s'\) requires \(s'\ge(3+\sqrt5)/2\), even for initial size below \(2m\).

*Proof.* Let \(r\) run through prime powers, set \(v=r^2+r+1\) and take a Singer Sidon set of \(k'=r+1\) residues modulo \(v\). Put \(M=\lfloor v/a^2\rfloor=pv+j\), where \(0\le j<v\). In \([M]\) each residue has \(p\) or \(p+1\) representatives. The residues with an extra representative form a cyclic interval of length \(j\). Among translates of the Singer set their number has mean \(k'j/v\), and translation by one changes it by at most one. Choose a translate with count within one of the mean. Let \(C\) be the union of its full fibres and take one representative per fibre for the target. The target is Sidon by reduction modulo \(v\). Then \(|C|=k'M/v+O(1)\), \(k'/m\to a\), and \(|C|/m\to1/a\). This extends the two-representative construction to a bounded number \(d_a=\lceil1/a^2\rceil\) of representatives per residue. [Two-representative construction, Proposition 5](../upper-deletion-sharper/NOTES.md) · [Singer construction in Bailleul and Riblet, §2.1](https://arxiv.org/abs/2605.03181)

An additive quadruple in \(C\) has identical unordered residue pairs on the two sides. Thus it lies in one fibre or has two vertices in each of two fibres. A pair in different fibres belongs to at most \(d_a^2\) quadruples, since the two remaining points must be in those same fibres. Once \(L>d_a\), every rule 4 query is therefore within one fibre and receives a negative answer. It inserts an edge in that fibre, keeping maximum graph degree below \(L\). No stored triples are introduced. When no pair reaches codegree \(L^2\), every vertex is in at most \((d_a-1)(L^2-1)<L^3\) active quadruples, by counting the other vertices in its own fibre. Rule 5 never triggers. Rules 1–3 stay ineligible throughout, so \(F=\varnothing\) and \(U=C\).

The target gives \(\alpha(G)\ge k'\). If an independent set uses more than one point of a fibre, consecutive occupied positions in that fibre give a positive difference \(iv\), \(1\le i<d_a\), for each extra point. The multiplicity bound \(3L^2\) from §1 at these finitely many differences gives \(\alpha(G)\le k'+3(d_a-1)L^2=k'+o(m)\). The limiting ratio is consequently
\[
                 \frac{t}{1-x}=\frac{1/a-a}{1-a}=1+1/a .
\]
Choose \(a=(\sqrt5-1)/2\). Then \(1+1/a=(3+\sqrt5)/2\), \(1/a<2\), and \(a=1-1/(1+1/a)\). Every smaller positive \(s'\) includes this \(a\) in the required range and violates the inequality. The associated coefficient floor is \(\sqrt{(\sqrt5-1)/2}>0.7861513\) for this general slope argument. \(\square\)

## Reproduction and sources

Run from the repository root with Python 3.10+ and NumPy.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-slope/grid.py
python3 -B experiments/erdos530/upper-slope/check.py
scripts/check.sh
~~~

The first command verifies (8)–(9), including all centers, shifts and extendible cases needed by Lemma 4. The second checks the constants in the cover, the finite thresholds, the limiting coefficient and the obstruction. It also replays the full-fibre argument modulo 133 at lengths 332 and 399, using the existing Singer generator.

Phal and Gemini introduced the interval fingerprint and random-host argument for this upper-bound problem. Bailleul and Riblet proved the lower coefficient \(1/(3\sqrt3)\). The October 2026 sidon-palomar report is the earliest proof of \(2/(3\sqrt3)\) in the available sources, followed by Park's independent proof. The wider literature and priority could not be checked offline. [Phal and Gemini, §§3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
