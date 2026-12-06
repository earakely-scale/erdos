# Deleting vertices from the terminal graphs for Erdős #530

Let \(\ell(N)\) be the minimum, over \(N\)-point real sets, of the largest size of a Sidon subset. Sidon sets have distinct unordered two-term sums, including doubles. Write \([M]=\{1,\ldots,M\}\) and \(m=\sqrt M\).

**Theorem 1.** For every integer \(N\ge 2^{1024}\), some \(N\)-element subset of \([2N]\) has every Sidon subset strictly smaller than \((24/25)\sqrt N\). Moreover,
\[
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}
 \le \sqrt{\frac{23}{25}} < 0.95916631 .
\]
At the original target size \((31/32)m\) the deletion argument gives the limiting coefficient \(\sqrt{31/32}<0.98425099\). The stronger result uses the existing outer cover at target size \((23/25)m\). These are paper proofs with an exact integer certificate. The Lean theorem at \(N\ge2^{512}\) gives \(74/75\). The previous paper bound on the limsup was below \(0.98662345\). [Lean result](../../../ErdosSwarm/Erdos530Gap75/Main512.lean) · [Previous deletion calculation, §5](../upper-smaller-k3/NOTES.md) · [Outer cover, §§4–5](../upper-large-deficit/NOTES.md)

There are two estimates for a terminal graph on \(U\). Write \(x=\alpha(G)/m\), \(u=|U|/m\) and \(t=u-x\). Section 2 subtracts an explicit positive term from the old graph mean at the same \(x,u\) whenever \(x+(\sqrt2-1)t>1\) in the limit. Sections 3–5 show that every limiting pair with \(x\ge23/25\) satisfies
\[
                       x+\frac{2}{25}t\le1.                         \tag{1}
\]
Thus the slope in the bound for \(u\) as a function of \(1-x\) is \(23/2\). The earlier slope was 95. This controls independent sets in the terminal graph, which may themselves contain additive quadruples. [Earlier multiplicity and slope estimates, §4](../upper-deletion-constant/NOTES.md)

## 1. A strict correction for graphs containing paths

**Lemma 2.** Let \(G_q\) be the induced graph obtained by retaining each vertex independently with probability \(0<q<1\), and put \(\delta=1-q\). Write \(T=\tau(G)=|V(G)|-\alpha(G)\) for the minimum vertex cover size. Let \(p\) be the maximum number of vertex-disjoint paths on three vertices, allowing both ends of a path to be adjacent. Then
\[
 \mathbb E\tau(G_q)\ \ge\ q^2T+\frac{q^2\delta^4p^2}{16T}.          \tag{2}
\]
Take the last term as zero at \(T=0\). Equality in the old bound \(\mathbb E\tau(G_q)\ge q^2T\) holds exactly for disjoint unions of edges and isolated vertices.

*Proof.* Let \(\nu\) be the maximum matching size and \(k=T-\nu\). A vertex-minimal induced witness \(W\) with \(\tau(G[W])=T\) satisfies \(|W|\le T+\nu\). Indeed, let \(I\) be a maximum independent set of \(G[W]\). If Hall's condition fails from \(I\) to \(W\setminus I\), take a minimal deficient \(D\subseteq I\) with neighborhood \(B\). For any \(a\in D\), a matching saturates \(D\setminus\{a\}\) into \(B\), and \(|B|=|D|-1\). A cover of \(G[W\setminus\{a\}]\) uses at least \(|B|\) vertices in \(D\cup B\). Replacing its vertices there by \(B\) covers \(G[W]\), contradicting vertex minimality. Hence \(I\) is matchable and \(|W|=T+|I|\le T+\nu\). This uses the crown exchange in the Erdős–Gallai witness proof. [Witness lemma, §3](../upper-canonical-deletion/NOTES.md)

For \(0\le r\le\delta\), first retain at probability \(1-r\). Restoring deleted vertices of \(W\) to a cover of its surviving subgraph gives expected surviving cover number at least \(T-r(2T-k)\). Thin again at probability \(q/(1-r)\) and apply the accepted graph mean to this second thinning. The excess over \(q^2T\) is at least \(q^2(rk-r^2T)/(1-r)^2\). With \(r=\min(\delta,k/(2T))\) this is at least \(q^2rk/2\), for \(T>0\). [Graph mean, Lemma 3](../upper-deletion-constant/NOTES.md)

Fix a maximum matching. In each packed path choose an edge outside that matching. It survives with both endpoints clear of surviving matching edges with probability at least \(q^2\delta^2\), by deleting their at most two partners. The successful choices and the surviving matching edges form a matching. This gives excess at least \(q^2(\delta^2p-k)\). If \(k<\delta^2p/2\), this exceeds \(q^2\delta^2p/2\). Otherwise \(r\ge\delta^2p/(4T)\), since \(p\le T\). Both estimates imply (2). Each isolated edge requires one cover vertex exactly when both its ends survive. Every graph with a vertex of degree at least two has \(p>0\). \(\square\)

## 2. Arithmetic constraints on graphs close to a matching

Use the five-rule refinement on an initial container \(C\), \(|C|\le Am\), with \(A=401\). Its integer threshold is \(L\ge3\). An additive quadruple means a four-element set with an equality of disjoint pair sums. At termination the maximum graph degree is below \(L\). At most
\[
                     Q_4=AmL^3
\]
additive quadruples on \(U\) contain no graph edge. Indeed there are at most \(|C|L^3/4\) active quadruples and at most \(2|C|L^2/3\) stored triples, each with at most three completions. The record \(F\) has size at most \(32Am/L\) and is disjoint from \(U\). A covered target lies in \(F\cup U\) and is independent on \(U\). These insertion and stopping estimates hold for every \(L\ge3\). Throughout the asymptotic arguments \(L\) is of order \(m^{1/16}\). Section 5 specifies its finite value. [Five rules and accounting, §1](../upper-canonical-deletion/NOTES.md) · [Edge-free quadruples on all vertices, §1](../upper-new-cover/NOTES.md)

For an independent \(S\subseteq U\), let \(r_S(d)\) count representations \(a-b=d>0\). Two such representations form a three-term progression or give a disjoint comparison. Each additive quadruple gives two disjoint comparisons. At a midpoint with \(j\) progressions, the outer pairs give \(\binom j2\) quadruples, with common sum determining the midpoint. Since \(j\le1+\binom j2\),
\[
 \sum_{d>0}(r_S(d)-1)_+\le\sum_{d>0}\binom{r_S(d)}2
       \le |S|+3Q_4\le V,\qquad V=4AmL^3.                           \tag{3}
\]
In particular \(r_S(d)\le1+\sqrt{2V}\). At any given sum, the number of unordered off-diagonal seed pairs is at most \(1+\sqrt{2Q_4}\), by comparing pairs of that sum. Thus all ordered sum counts and all nonzero signed difference counts in \(S\) are bounded by
\[
                           J=64\sqrt m\,L^{3/2}.                    \tag{4}
\]

We will also use \(P=2^{16}m^{3/2}L^{1/2}\) as a bound for the number of ordered solutions \(v+w=2a\) in all of \(U\). We assume \(L^2\le m\). The graph has at most \(AmL\) edges and each lies in at most \(3Am\) quadruples. Therefore \(e_4(U)\le Q_4+3A^2m^2L\le(A+3A^2)m^2L\). With \(r_U^+(j)\) the ordered sum count, the energy identity and the comparison proving (3) give
\[
 \sum_j r_U^+(j)^2=|U|^2+2\sum_{d>0}r_U(d)^2
 \le |U|^2+2\binom{|U|}{2}+4(|U|+3e_4(U))\le39A^2 m^2L .
\]
Cauchy–Schwarz on \(j=2a\), \(a\in U\), proves the assertion for \(P\).

We use the following window estimate also for weights \(0\le w_v\le1\). Put \(r_w(d)=\sum_{v-z=d}w_vw_z\). Integrating the square of \(\sum_v w_v{\bf1}_{[v,v+D]}\) and applying Cauchy–Schwarz gives, for any real \(D>0\),
\[
 \frac{(\sum_v w_v)^2}{M+D}
 \le 1+\frac{\sum_v w_v^2+2\sum_{d>0}(r_w(d)-1)_+}{D}.            \tag{5}
\]
Here \(\sum_{d\ge1}(1-d/D)_+\le D/2\) by right rectangles. In particular, excess \(o(m^2)\) on \(O(m)\) points implies \(\sum w_v\le(1+o(1))m\), by taking \(D=\epsilon M\) and then \(\epsilon\downarrow0\). Applied to (3), this gives \(x\le1+o(1)\). [Unweighted window identity, §2](../upper-canonical-deletion/NOTES.md)

**Lemma 3.** If an induced subgraph on \(U'\subseteq U\) is a matching with \(e\) edges and isolated vertices, then \(|U'|-(2-\sqrt2)e\le(1+o(1))m\), uniformly in \(U'\).

*Proof.* Give isolated vertices weight one and matched vertices weight \(1/\sqrt2\). Among positive-difference pairs discard the \(e\) graph edges. Comparisons at three distinct endpoints cost \(O(P)\). Four-sets with no edge cost \(O(Q_4)\). For a four-set with precisely one graph edge \(v w\), the other pair has sum \(v+w\) or a prescribed nonzero signed difference. Take all isolates and one uniformly and independently chosen endpoint of each matching edge. The other pair is included with probability at least \(1/4\). Each resulting independent set contains at most \(3J\) such pairs by (4). Thus there are at most \(12J\) completions per edge. Remove pairs involved in all these comparisons, at cost \(O(P+Q_4+eJ+e)=o(m^2)\), with at most 24 orderings per four-set. In every remaining comparison the four vertices form two matching edges. The partners of the first pair in the matching determine the second pair. Thus a distance occurs at most twice, and in a double each pair has weight product \(1/2\). Restoring all removed pairs adds \(o(m^2)\) total excess. Equation (5) gives the claim. \(\square\)

**Corollary (terminal graph mean).** Removing the \(3p\) vertices of a maximum path packing leaves such an induced matching, with \(e\le\tau(G)\). Lemma 3 yields \(3p/m\ge x+(\sqrt2-1)t-1-o(1)\). Along a sequence with limiting parameters \(x,u\) and \(t=u-x>0\), substitute this estimate into Lemma 2 and use \(\mathbb E|V(G_q)|=q|U|\) to obtain
\[
 \limsup\frac{\mathbb E\alpha(G_q)}m
 \le qx+q(1-q)t-
 \frac{q^2(1-q)^4}{144t}\bigl[x+(\sqrt2-1)t-1\bigr]_+^2 .          \tag{6}
\]
At \(t=0\) the correction is zero. The first two terms equal \(q^2x+q(1-q)u\). The counting proof of (6) works for any \(L=o(m^{1/3})\), since \(Q_4,P,mJ=o(m^2)\). In particular it applies to the previous refinement at \(L=\lceil m^{5/32}\rceil\).

**Corollary (previous crossover).** Put \(b=(6.997-1)/32\) and use the previous target \(\kappa=31/32\) and slope 95. Write \(a=\sqrt2-1\). If a fraction \(\theta\in[0,1]\) of the correction in (6) is used, the limiting coefficient from these inputs is at most \(\kappa/\sqrt{q_\theta}\), where
\[
 (1+b)q_\theta-\tfrac{96}{95}bq_\theta^2
 -\theta\,\frac{b(96a-1)^2}{95\cdot96\cdot144}\,q_\theta^2(1-q_\theta)^4
 =\kappa,\qquad 0.964<q_\theta<0.965 .
\]
The upper coefficient lies in \((0.986623438006,0.986623438009)\) at \(\theta=0\) and in \((0.986623437800,0.986623437803)\) at \(\theta=1\). [Earlier width and limiting argument, §5](../upper-smaller-k3/NOTES.md) · [Small-deficit cutoff tending to zero, Corollary 6](../upper-deletion-constant/NOTES.md) · [Exact root brackets](check.py)

To check the maximization, write \(\lambda=1-x\) and \(c=\theta q^2(1-q)^4/144\). On that \(q\)-interval the corrected mean \(q(1-\lambda)+q(1-q)t-c(at-\lambda)_+^2/t\) increases with \(t\), since the derivative of the last quotient in \(t\) lies in \([0,a^2]\). Below \(\lambda=b/95<1/100\) insert the old bound \(t\le96\lambda\). The resulting slope in \(\lambda\) is \(q(96(1-q)-1)-c(96a-1)^2/96>0\). Above the crossover insert \(t\le b+\lambda\). The uncorrected slope is \(-q^2\), and the absolute derivative of the quotient there is at most \(2a(1-a)+a^2\le1\). The maximum of this upper bound occurs at the crossover. Its value is strictly increasing in \(q\) on the displayed interval since the uncorrected quadratic is increasing and \(q^2(1-q)^4\) is decreasing. Formally apply the old outer cover with any width parameter \(b'>b\) sufficiently near \(b\), perform this calculation with \(b'\), and let \(b'\downarrow b\). Continuity and the concentration argument of §5 give the claimed coefficient.

## 3. Differences between an independent set and the remaining vertices

**Lemma (distance packing).** Fix an independent set \(S\) and \(B\subseteq U\setminus S\). For a real \(H\ge1\) assume \(2|B|J\le H^2\). After discarding at most
\[
 D_{\rm bad}=
 8|B|^2J|S|/H^2 + E(1+300J+8H)+48P+100Q_4,\qquad E=|B|L,          \tag{7}
\]
incidences of \(B\times S\), the surviving unsigned distances avoid the positive differences of \(S\) and each occurs at most twice.

*Proof.* For an integer isometry \(g(z)=\pm z+c\) call it heavy if \(|B\cap g(S)|\ge H\). Images of \(S\) under two distinct isometries meet in at most \(J\) points, by (4) applied to their composition with an inverse. If there are \(b\) heavy maps, mark \(h=\lceil H\rceil\) points of \(B\) for each. Cauchy–Schwarz on the mark multiplicities gives \((bh)^2\le |B|(bh+b(b-1)J)\). Thus \(b\le 2|B|/H\). Closing the list under inversion and removing all outsiders in two listed images costs at most \(8|B|^2J/H^2\) outsiders. Each remaining outsider \(x\) has at most one listed map sending \(x\) into \(S\).

The graph on \(S\cup B\) has at most \(E\) edges because \(S\) is independent. Remove graph-edge incidences. For an incidence whose distance is realized inside \(S\), choose one realizing seed pair. Shared endpoints give a three-term progression. With four endpoints the quadruple is edge-free or contains an edge from the outsider to a seed point. For a fixed edge, the other two seed points have prescribed sum or nonzero signed difference, giving at most \(3J\) completions.

Compare two distinct incidences \((x,a),(y,c)\) of equal distance. Shared endpoints again give progressions. With four endpoints the quadruple can be edge-free, or have an outsider edge \(xy\) with at most \(3J\) seed completions. All remaining possibilities have a crossed edge \(xc\) or \(ya\). The unique isometry taking \(x\) to \(c\) and \(a\) to \(y\) is determined by its sign and the first image. For an unlisted map and fixed \(xc\) there are fewer than \(H\) choices for \(a\) with image in \(B\). Reversing the comparison treats \(ya\), since the list is inverse-closed. Remove incidences in these bad comparisons. For the first two counts together, 24 orderings per four-set and six per progression suffice at each use. Even charging both incidences of every bad comparison gives the allowances \(100Q_4,300EJ,48P,8HE\) in (7). For every surviving comparison the map is listed. Uniqueness at \(x\) determines the partner \((g(a),g(x))\), hence the multiplicity bound. This extends the unsigned-distance packing argument to independent seeds with repeated differences. [Sidon-seed packing, §3](../upper-threshold/NOTES.md) \(\square\)

Let \(R>0\), put \(y_v=R(v-1/2)/M\) and \(\mu=(R/m)\sum_{a\in S}\delta_{y_a}\). Let \(W\) be an even nonnegative kernel of integral one, decreasing on the positive half-line, and \(E_W(\mu)=\iint W(y-z)\,d\mu(y)d\mu(z)\). Then
\[
 E_W(\mu)+\frac Rm\sum_{x'\in B}\int W(y_{x'}-z)\,d\mu(z)
 \le R+\frac{R^2 W(0)}{m^2}\bigl(D_{\rm bad}+2V+|S|\bigr).         \tag{8}
\]
Indeed \(\sum_{d\ge1}W(Rd/M)\le M/(2R)\). Good incidences spend at most twice the weight of each distance outside the seed differences. Replacing each represented seed distance by its full multiplicity costs at most \(2VW(0)\) by (3), and the seed energy includes both orders and \(|S|\) diagonal terms.

## 4. A two-tent bound at every position and scale

**Lemma 4.** Put \(T_h(z)=(1-|z|/h)_+/h\), \(W=T_{1/12}/4+3T_6/4\), and \(s=25/2\). For \(R=n/12\ge25/2\) with \(n\) integral, every finite nonnegative atomic measure \(\mu\) on \([0,R]\) and every \(y\in[0,R]\) satisfy
\[
 E_W(\mu)+s\int W(y-z)\,d\mu(z)
 \ \ge\ 2\mu([0,R])-R+2+1/50.                                    \tag{9}
\]

*Proof and certificate.* Round all coordinates \(z\) to the node with index \(\lfloor12z+v\rfloor\), using the same uniform \(v\in[0,1)\) for the seed and the test position. A rounded difference takes the two integers adjacent to its scaled difference with the linear interpolation probabilities. All knots of \(W\) are on the mesh. Thus both terms on the left of (9) are exactly the expectations of their grid versions.

Write \(w_d=W(d/12)=[(72-|d|)_++1728{\bf1}_{d=0}]/576\). The matrix \(G_{jk}=w_{j-k}\), \(0\le j,k\le n\), is positive semidefinite. The broad tent counts overlaps of integer windows of length 72 and the narrow tent gives a positive diagonal. For center \(i\) the checker finds charges \(c_j\) satisfying
\[
 (Gc)_j+(25/4)w_{j-i}\ge1\quad(0\le j\le n),\qquad
                      c^TGc\le n/12-2-1/50.                       \tag{10}
\]
For a rounded mass vector \(v'\ge0\), expand \((v'-c)^TG(v'-c)\ge0\). The lower bound for \((v')^TGv'+s\sum_j w_{j-i}v'_j\) is \(2\sum_jv'_j-c^TGc\), proving (9). This charge argument uses the positive-semidefinite test from the previous cover. [Grid charge inequality, §3](../upper-smaller-k3/NOTES.md)

Here are the finite domains and the extension to all lengths. Clip the two arm lengths \(i,n-i\) to at most 720, then reflect so the left arm is the shorter one. Their sum stays at least 150. For every resulting length \(n'\in[150,1440]\) the checker covers all centers from \(\max(0,n'-720)\) through \(\lfloor n'/2\rfloor\). For a block of centers it uses the smaller of the scores from its two endpoints at each node, which is a lower bound throughout the block. A failed block is bisected. The charges are in units of \(1/(12\cdot2^{16})\). Twenty-eight projected iterations propose them, followed by a coordinatewise upward repair. Two box sums give the exact potential. The checker verifies both inequalities in (10) with integers and bounds its signed 64-bit sums and products. The proof depends only on the verified inequalities.

When an arm has length 720, its midpoint is a cut. The checker verifies that every charge within 72 nodes of the cut equals \(1/12\) and that the local score there vanishes. Insert any number of nodes of this same charge at that cut. All old potentials are preserved since the finite-range kernel sees a constant wherever its interactions cross the cut. Every new potential is one since \(\sum_{d\in\mathbb Z}w_d=12\). Old local scores are preserved and new scores vanish. The energy increases by \(1/12\) per inserted node, exactly the increase of \(n/12\). The two cuts can be stretched independently. The computation certified 254,581 reflected cases in 23,035 blocks, including 721 cases with cuts. [Exact checker](check.py) \(\square\)

**Corollary (terminal width).** For a sequence of terminal graphs with \(x_m=\alpha(G)/m\to x\ge23/25\) and \((|U|-\alpha(G))/m\to t\), one has \(t\le s(1-x)\). Take \(S\) maximum independent. By (5), \(x\le1\). If \(\lambda=1-x>0\), choose \(R=\lceil12/\lambda\rceil/12\). Then \(1\le R\lambda\le1+\lambda/12\). If \(t>s\lambda\), there are at least \(\lceil sm/R\rceil\) outsiders for large \(m\). Take exactly that many in \(B\). With \(H\) of order \(m^{7/8}\), (4) gives \(J=O(m^{19/32})\) and \(2|B|J\le H^2\) eventually. In (7) the set-aside term is \(O(m^{59/32})\), the light-map term \(O(m^{31/16})\), and the other terms are also \(o(m^2)\). The error in (8) tends to zero for this fixed \(R\).

Since \(R|B|/m\ge s\), the left side of (8) is at least the average over \(x'\in B\) of (9)'s left side. By (9) its lower limit is at least \(R+1/50-2\lambda/12>R\), a contradiction. For \(x=1,t>0\), choose any fixed grid length \(R\ge25/2\) with \(Rt>s\). The same lower limit is now \(R+2+1/50\). This proves (1), including the endpoint.

## 5. Deletion and host size

For an outer target \(\kappa m=(1-\sigma)m\), \(0<\sigma\le2/25\), use the fixed \(2/25\) row of the outer cover. It contains every Sidon set of size at least \(\lceil\kappa m\rceil\), has log count \(o(m)\), and has \(|C|\le401m\). Refinement records \(o(m)\) vertices and has log count \(o(m)\) per container. Indeed the set \(F\) replays the deterministic queries, since a positive query records its vertices and a negative query contains a vertex outside the target. With \(L>32\), summing over subsets of size at most \(32|C|/L\), using weight \(32/L\), bounds the normalized log count by \((32A/L)(1+\log(L/32))\). Discard pairs with \(\alpha(G)+|F|<\kappa m\). On the remaining pairs, every subsequential limit satisfies \(1-\sigma\le x\le1\). [Outer row and fingerprint count, §§4–5](../upper-large-deficit/NOTES.md) · [Replay bound, §1](../upper-new-cover/NOTES.md)

**Dependence on the improvement.** If \(t\le s(1-x)\) on those limits, the graph mean gives
\[
 \limsup \max_{(F,G)}
 \frac{|F|+\mathbb E\alpha(G_q)}m
 \ \le\ B_{\sigma,s}(q)=q\big[1+\sigma\,(s(1-q)-1)_+\big].          \tag{11}
\]
Indeed the graph mean divided by \(m\) is at most \(q(x+(1-q)t)\), and \(0\le1-x\le\sigma\). Compactness in the bounded \((x,u)\)-region justifies taking a maximizing sequence. An additional outer width \(u\le1+b\) replaces \(\sigma\) in (11) by \(\min(\sigma,b/(s-1))\) for \(s>1\), by maximizing at the intersection of \(t\le s(1-x)\) and \(t\le b+1-x\) when the coefficient is positive. This recovers the previous crossover formula at \(s=96\). [Previous limiting calculation](../upper-smaller-k3/NOTES.md)

Any \(q>1/2\) with \(B_{\sigma,s}(q)<\kappa\) gives limiting coefficient at most \(\kappa/\sqrt q\). To see this, take \(M=\lfloor N/q\rfloor\) and independently retain the integers with probability \(q\). Choose a fixed positive deviation inside the mean gap. For each pair, the probability of reaching \(\kappa m\) is exponentially small in \(m\), since changing one retention bit changes \(\alpha(G_q)\) by at most one on \(O(m)\) vertices. The pair count is \(\exp(o(m))\). Exactly \(N\) survivors has probability at least \(1/(M+1)\), because \(N<(M+1)q<N+1\) puts \(N\) at a binomial mode. Hence some exact-size host avoids every bad event, and \(M\le2N\). Integer sizes below \(\lceil\kappa m\rceil\) are strictly below \(\kappa m\le(\kappa/\sqrt q)\sqrt N\). [Concentration and exact size, Lemma 4](../upper-deletion-constant/NOTES.md)

For \(s=25/2\) and \(\sigma<1/s\), (11) equals \(q\) near \(\kappa\). For \(\sigma=1/s\), putting \(q=\kappa-d\) gives \(B_{\sigma,s}(q)=q(1+d)=\kappa-(1-q)d<\kappa\) for small \(d>0\). Letting \(q\uparrow\kappa\) gives \(\sqrt\kappa\) in both cases. Substitution of \(1/32\) and \(2/25\) gives the two limiting coefficients in Theorem 1.

### Finite calculation for \(24/25\)

Take \(\sigma=2/25,\ \kappa=23/25,\ q=(23/24)^2,\ \delta=1-q\). Put \(m_0=2^{512}\), \(y=m/m_0\ge1\), and use
\[
       L=\lfloor 2^{46}y^{1/16}\rfloor,\quad H=2^{434}y^{7/8},
       \quad f=32A/2^{46},\quad \lambda_0=1/1000 .
\]
Then \(3\le L,\ L^2\le m,\ |F|\le fm\). In a retained pair \(x\ge\kappa-f\). Equation (5) with \(D=M/10^7\) and (3) gives \(x\le1+10^{-6}\). The squared upper bound is \((1+10^{-7})(1+10^7(Am+2V)/m^2)\), largest at the starting parameter bounds.

Let \(\lambda=\max(\lambda_0,\min(\sigma,1-x))\) and \(R=\lceil12/\lambda\rceil/12\), so \(25/2\le R\le1000\), \(x\ge1-\lambda-f\). If \(t=u-x\ge s\lambda\), take \(|B|=\lceil sm/R\rceil\le14m/R\). We have \(|S|\le2m\). With \(2(14m)J\le H^2\), the upper error in (8) is bounded by
\[
 W(0)\left[
 3136\,\frac{mJ}{H^2}
 +\frac{14 R L}{m}(1+300J+8H)
 +\frac{R^2}{m^2}(48P+100Q_4+2V+Am)\right]<0.0004 .              \tag{12}
\]
Here \(3136=8\cdot14^2\cdot2\) comes from the discarded outsiders. At \(m_0\) one has \(L=2^{46},J=2^{331}\), \(W(0)=25/8\). For larger \(y\), use \(L\le2^{46}y^{1/16}\), \(J\le2^{331}y^{19/32}\). The normalized terms \(mJ/H^2,\ L/m,\ LJ/m,\ LH/m,\ P/m^2,\ Q_4/m^2,\ 1/m\) carry powers of \(y\) at most \(-5/32,-15/16,-11/32,-1/16,-15/32,-13/16,-1\), respectively. The packing side condition also persists. On the other hand (9) gives at least \(R+1/50-2(\sigma/12+1000 f)>R+0.0004\). Consequently \(t<s\lambda\).

For \(x\le1-\lambda_0\) use \(x\le1-\lambda\). For \(x\ge1-\lambda_0\) use \(x\le1+10^{-6}\). Both give \(u<2\). Since \(s\delta>1\), the mean, including the record, divided by \(m\) is at most
\[
 f+q\max\{1+(s\delta-1)\sigma,\ 1+10^{-6}+s\delta\lambda_0\}
                       <\kappa-0.00013 .
\]
Take \(z=10^{-4}\). The concentration lemma gives individual bad-pair probability at most \(\exp(-z^2m/(8\delta))\), using \(|U|\le2m\) and \(z<4\delta\).

The outer count is at most \(M^{\lfloor2p_0m\rfloor+1}\) with \(p_0^3=3240000\log M/(\sigma m)\). At the starting point \(p_0<2^{-158}\). Its normalized log bound is decreasing here, as are \((1+\log(L/32))/L\) and \(\log m/m\). Including the exact-size factor gives a normalized logarithm at most
\[
 (2\cdot2^{-158}+1/m_0)(1024\cdot0.7)
 + f(1+41\cdot0.7)+(3\cdot512\cdot0.7)/m_0
 <6\cdot10^{-9}< z^2/(8\delta).
\]
We used \(\log2<0.7\), \(\log(M+1)\le3\log m\), and the decrease of \((\log m)^{4/3}/m^{1/3}\) for \(\log m>4\). For \(N\ge2^{1024}\) we have \(m\ge m_0\). The union and exact-size argument above now proves the finite assertion, since \(\kappa/\sqrt q=24/25\). [Outer count, §5](../upper-large-deficit/NOTES.md) · [Finite rational comparisons](check.py)

## 6. Terminal graphs that attain the graph mean

**Proposition 5.** For each fixed \(1/\sqrt2\le a<1\), there are initial containers of size \(O(m)\) for the five-rule refinement whose terminal graphs are matchings with isolates and have \((x,u)\to(a,1/a)\). These graphs attain the uncorrected graph mean at every retention probability. At \(a=1/\sqrt2\) they attain Lemma 3 asymptotically.

*Proof.* Use the lifted Singer sections of the outer-cover obstruction. For prime powers \(h\to\infty\), take a cyclic Sidon set of size \(k=h+1\) modulo \(v=h^2+h+1\). Let \(M=\lfloor v/a^2\rfloor\), so each residue has one or two representatives in \([M]\). For a translate of the cyclic set let \(j\) count the residues with two representatives. Its translation average is \(k(M-v)/v\). The doubled residues form a cyclic interval, so shifting by one changes \(j\) by at most one. Choose a translate within one of the average. Let \(C\) contain every representative of its residues, and take a target choosing one representative per residue. This target is Sidon by reduction. [Lifted sections, §6](../upper-large-deficit/NOTES.md) · [Singer construction used by Bailleul and Riblet, §2.1](https://arxiv.org/abs/2605.03181)

Every additive quadruple in \(C\) is the rectangle on two doubled residues. Indeed equality fixes the unordered pair of residue classes, and four distinct vertices require two representatives of each of two classes. Conversely their two cross sums agree. While \(b\) double fibres have no graph edge, the active rectangles are exactly their \(\binom b2\) pairs. A full fibre pair belongs to \(b-1\) of these rectangles. Two points in distinct fibres occur together in at most one. As long as \(b-1\ge L^2\), rule 4 asks for a full fibre pair and receives a negative answer. It inserts that pair as an edge. Rules 1–3 never trigger, and once \(b-1<L^2\) the vertex degrees in active rectangles are also below \(L^3\). The result has \(j-\min(j,L^2)\) disjoint edges and all other vertices isolated. Thus \(\alpha=k+O(L^2)\) and \(|U|=k+j\). Since \(L^2=o(m)\), the claimed limits follow. At \(a=1/\sqrt2\) one has \(t=1/\sqrt2\), giving \(x+(\sqrt2-1)t=1\). \(\square\)

## Reproduction and sources

From the repository root run the following commands.

~~~sh
python3 -B experiments/erdos530/upper-deletion-sharper/check.py
python3 -B experiments/erdos530/upper-deletion-sharper/check_examples.py
python3 -B experiments/erdos530/upper-large-deficit/check.py
~~~

Use Python 3.10 or later. The first checker uses NumPy and verifies all grid cases and the finite host calculation with integers or fractions. The second uses the earlier independence-number routine (which imports mpmath) and the existing Singer generator. It tests all 33,868 labelled graphs on at most six vertices at three retention probabilities, five lifted examples modulo 133 and the packing calculation on a reflected seed with repeated differences. The last checker replays the inherited outer cover.

Phal and Gemini supplied the fingerprint and random-host argument for the upper bound. Bailleul and Riblet proved the lower coefficient \(1/(3\sqrt3)\). The October 2026 sidon-palomar report is the earliest proof of \(2/(3\sqrt3)\) in the available sources, followed by Park's independent proof. The wider literature was unavailable offline. [Phal and Gemini, §§3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
