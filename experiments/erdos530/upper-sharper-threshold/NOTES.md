# Finite thresholds approaching \(\sqrt{23/25}\) in Erdős #530

Let \(\ell(N)\) be the minimum, over \(N\)-element subsets of the reals, of the largest size of a Sidon subset. Distinct unordered pairs in a Sidon set have distinct sums, including pairs with repeated summands. Write \([M]=\{1,\ldots,M\}\).

**Theorem 1.** Put \(q=23/25\). For every row below and every integer \(N\ge\lceil q\,2^B\rceil\), there is an \(N\)-point subset of \([2N]\) whose Sidon subsets all have size strictly less than \(c\sqrt N\). In particular, \(\ell(N)<c\sqrt N\) for every \(N\ge2^B\).

| \(c\) (exact) | \(B\) |
|---:|---:|
| \(24/25=0.96\) | 342 |
| \(1919/2000=0.9595\) | 370 |
| \(0.95917\) | 506 |
| \(0.95916631\) | 698 |
| \(0.9591663046627\) | 1024 |

**Corollary 2.** Every rational \(c>\sqrt{23/25}\) has an explicit finite threshold. More precisely, take any row \((c,B)\) of Theorem 1, put \(\rho=10^{-20}\lfloor10^{20}\sqrt q\rfloor\), and let \(e_j=\lceil\log_2(j+1)\rceil\). For each integer \(j\ge0\),
\[
 N\ge\left\lceil q\,2^{B+20j+8e_j}\right\rceil
 \quad\Longrightarrow\quad
 \frac{\ell(N)}{\sqrt N}<
 \sqrt q+\frac{c\rho-q}{2^j\sqrt q}.
\]

Thus the finite coefficients certified here have infimum \(\sqrt{23/25}\). The corollary also gives an upper error of order \(N^{-1/20}(\log N)^{2/5}\) in the normalized bound.

These are paper proofs with exact arithmetic checks. The preceding paper proof gave \(24/25\) from \(2^{1024}\) and the same limiting coefficient. The existing Lean theorem gives \(74/75\) from \(2^{512}\). [Preceding paper proof, Theorem 1](../upper-deletion-sharper/NOTES.md) · [Lean theorem](../../../ErdosSwarm/Erdos530Gap75/Main512.lean) · [Exact checker](check.py)

## 1. What the refinement records

Write \(m=\sqrt M\). We use the five-rule refinement on a container \(C\) of size \(n\le A m\), with integer level \(L\ge 12\). Querying a Sidon target gives a record \(F\) contained in the target and a graph \(G\) on \(U\subseteq C\setminus F\). The target lies in \(F\cup U\) and its points in \(U\) are independent. An additive quadruple is a four-element set admitting an equality of two disjoint pair sums. It is active when it contains neither a graph edge nor a stored triple. At termination the rule thresholds bound graph degrees by \(L\), stored triple degrees at a pair and a vertex by \(L,L^2\), and active quadruple degrees at a pair and a vertex by \(L^2,L^3\), all strictly. [Five rules and insertion counts, §1](../upper-canonical-deletion/NOTES.md)

**Record bound.** The first two rules together have at most \(n/L\) positive answers, since each removes at least \(L\) vertices. They record at most \(2n/L\) points. The next two rules each insert at least \(L^2\) new edges per positive answer and together insert at most \(2nL\) edges, by the insertion count. They record at most \(4n/L\) points. The last rule inserts at least \(L^3\) new triples per positive answer and at most \(6nL^2\) in total. It records at most \(6n/L\) points. Hence
\[
 |F|/m\le f(A,L)=12A/L,\qquad
 m^{-1}\log\#\{\text{outputs from }C\}\le f(A,L)(1+\log(L/12)).
 \tag{1}
\]
Indeed a query received a positive answer exactly when all its queried points belong to \(F\), so \(F\) determines the output. In the binomial sum over subsets of \(C\) of size at most \(fm\), give each point weight \(12/L\) and use \((1+12/L)^n\le\exp(12n/L)\). [Replay argument, §1](../upper-new-cover/NOTES.md)

**Multiplicity bound.** In any independent \(S\subseteq U\), every sum and every nonzero signed difference has at most \(J=3L^2\) ordered representations.

To see this, take a matching of \(k\ge1\) disjoint pairs of points of \(S\) with one common sum or one common positive difference. Any two pairs form an additive quadruple. The resulting \(\binom{k}{2}\) quadruples are distinct and edge-free. At most \(k(L^2-1)/2\) are active, by counting incidences with the \(k\) matched pairs. Each remaining quadruple contains a stored triple, which contains one full matched pair. Each pair belongs to at most \(L-1\) stored triples. For a given triple in these quadruples, its third vertex determines the other matched pair. This accounts for at most \(k(L-1)\) further quadruples. It follows that \(k\le L^2+2L-2\).

The off-diagonal pairs of a given sum already form a matching. Count both orders and at most one diagonal representation. For a given positive difference \(d\), the pairs \(\{a,a+d\}\) form disjoint paths in the integers. Alternating their edges partitions them into two matchings. Each edge gives one ordered representation of \(d\) and one of \(-d\). Both claims follow from \(2(L^2+2L-2)+1\le3L^2\). When \(S\) is Sidon we use \(J=2\) directly.

## 2. A finite incidence inequality

Put \(\delta=1-q=2/25\) and \(s=1/\delta=25/2\). The earlier two-tent certificate uses \(T_a(z)=(1-|z|/a)_+/a\) and \(W=T_{1/12}/4+3T_6/4\), with \(W_0=W(0)=25/8\). We use it at every length \(R=n'/12\ge s\) with \(n'\) integral. [Distance packing and two-tent certificate, equations (7)–(10)](../upper-deletion-sharper/NOTES.md)

Suppose \(A\le401\), \(L^2\le m\), \(m\ge2R\), and \(S\) is independent with \(|S|\le9m/8\). Let \(J\) bound its ordered sum and nonzero difference counts. Choose \(H=h\sqrt m\ge1\) with \(h^2\ge26J\). If \(|U\setminus S|\ge sm/R\), then
\[
 2R|S|/m-R+2+1/50\ \le\ R+E(R),\qquad E(R)=C_0+C_1R+C_2R^2,
 \tag{2}
\]
where
\[
\begin{aligned}
 C_0&=W_0\,1521J/h^2,\\
 C_1&=13W_0 L\left((1+300J)/m+8h/\sqrt m\right),\\
 C_2&=W_0\left(48\cdot2^{16}\sqrt{L/m}+A(108L^3+1)/m\right).
\end{aligned}
\]

For the proof, choose \(B'\subseteq U\setminus S\) of size \(\lceil sm/R\rceil\le13m/R\). In particular \(2|B'|J\le H^2\). The packing proof uses \(J\) to bound the seed completions of a fixed edge and the intersections of two distinct integer-isometry images of \(S\). The composition of one inverse with the other is a nonzero translation or a reflection. Its intersections count a signed difference or an ordered sum, so the bound in §1 applies at both uses. The global counts give \(Q_4=A m L^3\) on edge-free quadruples and \(V=4Q_4\) on seed difference excess. For the number of ordered progressions in \(U\), use the common container bound \(401m\) in both passes. The energy estimate gives \(P=2^{16}m^{3/2}\sqrt L\) since \(39\cdot401^3\le2^{32}\). [Counting bounds, equations (3)–(5)](../upper-deletion-sharper/NOTES.md)

In the energy upper bound (8) of the cited proof, the discarded outsiders contribute at most
\(8(13)^2(9/8)W_0J/h^2=C_0\). The at most \(|B'|L\) edges contribute \(C_1R\). The remaining numerator is at most \(48P+100Q_4+2V+Am\), giving \(C_2R^2\). The seed measure has mass \(R|S|/m\). Since \(R|B'|/m\ge s\) and \(W\ge0\), the energy upper bound dominates the average of the two-tent lower bound (9) over all centers in \(B'\). This gives (2).

## 3. Two passes at fixed levels

For a row take \(\kappa=c\rho\), \(m_0=2^b\) with \(B=2b\), \(L_2=2^l\), and \(\eta=2^{-a}\). In every row use \(L_1=2^{18}L_2\), \(h_1=2^{12}\), and \(h_2=2^{11}L_2\). The proof applies for every \(m\ge m_0\). Write \(f_1=f(401,L_1)\), \(f_2=f(2,L_2)\).

| \(b\) | \(l\) | \(a\) |
|---:|---:|---:|
| 171 | 27 | 13 |
| 185 | 30 | 14 |
| 253 | 44 | 20 |
| 349 | 63 | 30 |
| 512 | 95 | 45 |

Start from the fixed \(2/25\) outer covering row, valid for \(m\ge10^{14}\delta^{-2}\). Its containers have size at most \((1+4800\delta)m\le401m\). They cover every Sidon set of size at least \(\lceil qm\rceil\). Their number is at most \(M^{\lfloor2pm\rfloor+1}\), with \(p^3=3240000\log M/(\delta m)<1\). [Outer row and fingerprints, §§4–5](../upper-large-deficit/NOTES.md)

It suffices to cover targets \(I\) of size exactly \(k=\lceil\kappa m\rceil\). The checks include \(q<\kappa\le1-1/m_0\), so \(k\le m\). In the first pass \(S=I\setminus F_1\) is Sidon and \(|S|/m\ge\kappa-f_1\ge q\). If there are at least \(m\) remaining outsiders, apply (2) at \(R=s\) with \(J=2\). Its left side is at least \(R+1/50\), since \(s(1-q)=1\). The check \(E_1(s)<1/50\) excludes this. Hence the output \(F_1\cup U_1\) has fewer than \(k+m\le2m\) points. Use that entire output as the container for the second pass, as in the previous finite-threshold argument. [Fixed-threshold passes, §§1–2](../upper-threshold-k7/NOTES.md)

For the second graph let \(x=\alpha(G)/m\), \(t=|U|/m-x\), and take \(S\) maximum independent. Pairs with \(\alpha(G)+|F_2|<k\) can be dropped. The remaining pairs satisfy \(x\ge\kappa-f_2\ge q+\eta\). For the upper bound on \(x\), use the seed window estimate (5) of the preceding paper proof with width \(D=\eta M/2\). With \(A=2,L=L_2\) this gives
\[
 x^2 \le (1+\eta/2)\left(1+\frac{2A(1+8L^3)}{\eta m}\right)
 \le (1+\eta/2)^2 .
\]
The last step uses \(A(1+8L^3)/m\le\eta^2/4\). In particular \(|S|\le9m/8\) as \(\eta\le1/4\). [Seed window inequality](../upper-deletion-sharper/NOTES.md)

Set \(\lambda=1-x+\eta\), so \(\eta/2\le\lambda\le\delta\). Take \(R=\lceil12/\lambda\rceil/12\). Then \(s\le R\le R_*=3/\eta\) and \(R\lambda\le1+\delta/12\). If \(t\ge s\lambda\), there are enough outsiders for (2) because \(1/R\le\lambda\). Its left side is at least
\[
 R+1/50-\delta/6+2\eta R=R+1/150+2\eta R .
\]
The checker uses \(J=3L_2^2\) and verifies \(E_2(0)<1/150\) and \(E_2(R_*)<1/150+2\eta R_*\). Convexity of \(E_2(R)-2\eta R\) gives the same strict inequality throughout the interval, contradicting (2). Consequently every retained second graph satisfies
\[
                         x+\delta t<1+\eta .                       \tag{3}
\]

## 4. The deletion tail, the number of graphs, and the host size

Keep each integer of \([M]\) independently with probability \(q\). For \(y\ge1\) put \(A_y=1+q(y-1)\) and \(B_y=1+(1-\delta^2)(y-1)\). Write \(\alpha=\alpha(G)\), \(T=|U|-\alpha\), and let \(X\) be the surviving independence number. The graph moment lemma gives
\[
 \mathbb E y^X\le A_y^{\alpha-T}B_y^T\le A_y^{\alpha+\delta T}
 \le A_y^{(1+\eta)m}.
\]
The middle inequality follows from \(B_y\le (1+q(y-1))^{1+\delta}\) by Bernoulli's inequality and \(q(1+\delta)=1-\delta^2\). At deletion probability \(1/s\), equation (3) bounds the exponent \(\alpha+\delta T\). [Graph moment lemma, §5](../upper-threshold/NOTES.md)

For \(v\ge0\) write \(\psi(v)=\log(1-q+qe^v)\). Then \(\psi(0)=0\), \(\psi'(0)=q\) and \(\psi''(v)=p_v(1-p_v)\), where \(p_v=qe^v/(1-q+qe^v)\ge q>1/2\). Thus \(\psi(v)\le qv+q\delta v^2/2\). Set \(z=\kappa-f_2-q(1+\eta)>0\). A surviving target in this pair requires \(X\ge(\kappa-f_2)m\). Markov's inequality with \(y=e^v\), \(v=z/[q\delta(1+\eta)]\), gives per-pair probability at most
\[
                 \exp(-mD_*),\qquad D_*=\frac{z^2}{2q\delta(1+\eta)}. \tag{4}
\]

Let \(M=\lfloor N/q\rfloor\). Then \(N<(M+1)q<N+1\), so \(N\) is a mode of the binomial survivor count and has probability at least \(1/(M+1)\). Using (1) at both levels, the normalized log of \((M+1)\) times the number of graph pairs is at most
\[
 K(m)=(2p+1/m)\,2\log m+
       f_1(1+\log(L_1/12))+f_2(1+\log(L_2/12))
       +3\log(m)/m .                                                  \tag{5}
\]
Here \(\log(M+1)\le3\log m\) for \(m\ge2\). If \(K(m)<D_*\), the probability of any surviving target is strictly below the probability of exactly \(N\) survivors. Some \(N\)-element host therefore has every Sidon subset of size at most \(k-1<\kappa m\le c\sqrt N\). The last inequality uses \(M\le N/q\) and \(\kappa^2\le c^2q\). Also \(N\le M\le2N\). The choice \(m\ge2^b\) holds exactly when \(N\ge\lceil q\,2^{2b}\rceil\). [Exact-size lemma](../upper-deletion-constant/NOTES.md)

**Checking the cutoffs.** At each \(m_0\) the checker verifies the outer size and sampling hypotheses, \(L_i^2\le m_0\), \(2R_*\le m_0\), \(26J_i\le h_i^2\), the two record margins, the first incidence inequality, the seed window, both endpoints of the second incidence inequality, \(z>0\), and \(K(m_0)<D_*\). It checks the integer cutoff and its predecessor by division. The following are upper bounds rounded outward. The two incidence columns for pass 2 are ratios to \(1/150+2\eta R\).

| \(2b\) | \(E_1(s)/(1/50)\) | pass 2 at \(0\) | pass 2 at \(R_*\) | log cost / tail rate |
|---:|---:|---:|---:|---:|
| 342 | 0.045 | 0.510 | 0.898 | 0.994 |
| 370 | 0.029 | 0.510 | 0.898 | 0.942 |
| 506 | 0.029 | 0.510 | 0.898 | 0.840 |
| 698 | 0.029 | 0.510 | 0.898 | 0.908 |
| 1024 | 0.029 | 0.510 | 0.160 | 0.383 |

The components of (2) are constant or decreasing in \(m\) with \(L,h\) fixed. The seed window improves with \(m\), while the record fractions and (4) are fixed. In (5) both \((\log m)^{4/3}/m^{1/3}\) and \(\log m/m\) decrease for \(\log m>4\), which holds throughout. In evaluating (5) at \(m_0\) we use \(\log 2<7/10\), \(\log(L_i/12)\le\log_2(L_i/8)\log 2\), and a dyadic upper cube root for \(p\). Integer square roots round \(\sqrt{L_i}\) up and \(\sqrt{m_0}\) down in (2). This proves Theorem 1. The stated thresholds are sufficient for these parameters.

**Where the previous threshold came from.** At \(m=2^{256}\), substituting into the previous \(2^{1024}\) proof's level and heavy-map formulas gives \(L=2^{30}\), \(H=2^{210}\), \(J=2^{179}\). Its sufficient heavy-map ratio \(28mJ/H^2\) is \(917504\), whereas it must be at most one. Its record bound \(32\cdot401/L\) exceeds \(1.19\cdot10^{-5}\). The resulting loss \(2000f>0.0239\) in the old grid comparison exceeds the \(1/150\) margin. Even \(f\) alone in the old normalized record entropy exceeds the concentration budget \(10^{-8}/(8(1-(23/24)^2))\). The outer fingerprint and exact-size costs together are below that budget at this host size, and the old seed window passes. If its width conclusion were available, the old conditional mean gap would still exceed its deviation \(10^{-4}\). Equations (1)–(5) replace the failing packing and counting estimates. [Previous finite choices, §5](../upper-deletion-sharper/NOTES.md) · [Exact comparisons](check.py)

## 5. Arbitrary proximity to the limiting coefficient

Fix a base row. For \(j\ge0\) put \(v=2^{e_j}\), so \(j+1\le v\le2^j\). Replace the parameters by
\[
\begin{aligned}
 m'_0&=m_0\,2^{10j}v^4,  & L'_i&=L_i\,4^jv,\\
 h'_1&=h_1, & h'_2&=h_2\,4^jv,\\
 \eta'&=2^{-j}\eta, & \kappa'&=q+2^{-j}(\kappa-q).
\end{aligned}
\]
The new record fractions are \(f_i/(4^jv)\). This preserves \(\kappa'-f'_1\ge q\), \(\kappa'-f'_2\ge q+\eta'\), and gives \(z'\ge2^{-j}z\). Thus \(D'_*\ge4^{-j}D_*\).

Each \(L_i^2/m_0\) decreases, and \(26J_i/h_i^2\) is unchanged. In the first pass all coefficients in (2) are constant or decrease. The second-pass window \(A(1+8L_2^3)/m_0\) decreases by at least a factor \(2^{4j}\), enough for \((\eta')^2/4\). In the second pass \(J'_2=J_2(4^jv)^2\), so \(C'_0=C_0\). The terms \(L/m_0,LJ/m_0,Lh/\sqrt{m_0}\) in \(C_1\) scale by at most \(2^{-j}\), with equality for the last. The terms \(\sqrt{L/m_0},L^3/m_0,1/m_0\) in \(C_2\) scale by at most \(2^{-2j}\). The new endpoint is \(R'_*=2^jR_*\). Both endpoint checks therefore persist with their original margins. The condition \(2R'_*\le m'_0\) also persists.

For (5), each \(1+\log(L_i/12)\) is at least \(3\log2\). Its new value is at most \(j+1\) times the old one because \(e_j\le j\). The corresponding record cost consequently decreases by at least \(4^j\). Since \(b\ge14\), the ratio \(\log(m'_0)/\log(m_0)\) is at most \(1+14j/b\le2^j\). The normalized outer sampling term, proportional to \((\log m)^{4/3}/m^{1/3}\), scales by at most \(2^{4j/3-10j/3}=4^{-j}\). The other logarithmic terms scale by at most \(2^{-9j}\). Hence \(K(m'_0)<D'_*\) with the new levels, and the same monotonicity extends the estimate to every \(m\ge m'_0\). This proves the displayed implication in Corollary 2.

For the rate in that corollary, take the largest admissible \(j\). Then \(j=O(\log N)\), and the next cutoff gives \(N<q\,2^{B+20(j+1)+8e_{j+1}}=O(2^{20j}(j+2)^8)\). Therefore \(2^{-j}=O(N^{-1/20}(\log N)^{2/5})\). For any rational coefficient above \(\sqrt q\), the checker finds a suitable \(j\) by rational squaring and reruns every finite comparison at the resulting parameters.

## Reproduction and sources

From the repository root, run the finite checker and, if desired, the two inherited geometric certificates.

~~~sh
python3 -B experiments/erdos530/upper-sharper-threshold/check.py
python3 -B experiments/erdos530/upper-sharper-threshold/check.py --coefficient 0.95916630466255
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-deletion-sharper/check.py
python3 -B experiments/erdos530/upper-large-deficit/check.py
~~~

The finite checker uses the Python 3.10+ standard library. It prints both record costs, the outer and mode costs, the window and incidence comparisons, and the deletion rate. All pass/fail comparisons are rational. The two-tent checker uses NumPy and covers 254,581 reflected cases including the extensions to arbitrary length.

Phal and Gemini supplied the interval fingerprint and random-host method for the upper bound. On the lower side, Bailleul and Riblet proved the coefficient \(1/(3\sqrt3)\). The October 2026 sidon-palomar report is the earliest proof of \(2/(3\sqrt3)\) in the available sources, followed by Park's independent proof. The wider literature was unavailable offline. [Phal and Gemini, §§3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
