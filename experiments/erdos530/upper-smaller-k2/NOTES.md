# Splitting the weight of repeated distances in Erdős #530

Write \(m=\sqrt M\), \([M]=\{1,\ldots,M\}\), and let \(\ell(N)\) be the minimum, over all real \(N\)-point sets, of the size of their largest Sidon subset. The Sidon condition includes repeated summands.

**Theorem 1.** For \(R\in\{32,100\}\), put \(\tau=1/R\). If \(m\ge2^{240}\), there is a family covering every Sidon subset of \([M]\) of size at least \((1-\tau)m\), in which each member has at most \((1+7\tau)m\) points. Its log cardinality, divided by \(m\), is at most
\[
 B_m=2(3240000R)^{1/3}(2\log m)^{4/3}m^{-1/3}
       +2(\log m)/m
       +32A_0m^{-1/8}(1+\tfrac18\log m-\log32),
\]
where \(A_0=5\) at \(R=32\) and \(A_0=2\) at \(R=100\). Each target is contained in one member. These members are the graph refinements \(F\cup U\) of the initial one-step extension containers. The earlier theorem for this family gives \(K=35/4\). [Unsigned-distance cover, §§1–4](../upper-new-cover/NOTES.md)

**Theorem 2.** For every \(N\ge2^{480}\) there is an \(N\)-element subset of \([2N]\) whose largest Sidon subset has size strictly less than \((90/91)\sqrt N\). For \(N\ge2^{512}\) the bound improves to \((79/80)\sqrt N\), and for \(N\ge2^{720}\) to \((77/78)\sqrt N\). All three follow from the \(R=32\) cover. In particular they also bound \(\ell(N)\). The limiting upper coefficient from this row is at most \((31/32)/\sqrt{q_*}<0.98714056\), where \(q_*\) is the root in \((0,1)\) of \(679q^2-3744q+2976=0\).

These are paper proofs with an exact finite computation. The improvement in the cover comes from how a pair of occurrences shares its distance's weight. The improvement in the host bound also uses the graph-size estimate at a smaller deficit \(7/(96R)\). The earlier \(102/103\) bound is available from \(N\ge2^{196}\). [Unsigned-distance deletion, §5](../upper-new-cover/NOTES.md) · [Earlier finite thresholds, Theorem 1](../upper-threshold/NOTES.md) · [Graph-size and deletion estimates, §§2, 4–5](../upper-deletion-constant/NOTES.md)

**Lean status.** The \(77/78\) bound of Theorem 2 for \(N\ge2^{720}\) is also Lean-checked, as a bound on the Formal Conjectures function \(\ell\): `ErdosSwarm.Erdos530Gap78.visible_gap_78`, available through `import ErdosSwarm`, with axioms `propext`, `Classical.choice` and `Quot.sound` only. The Lean proof follows §§1–3 at \(R=32\) with two changes, recorded in the plan: the deletion tail comes from the graph exponential moment instead of the martingale lemma, and the grid test (3) is replayed in the Lean kernel from a box-witness certificate. Its first stage alone gives `visible_gap_89`, the bound \(88/89\) in the same range. Not in Lean: Theorem 1 at \(R=100\), the \(90/91\) and \(79/80\) rows with their thresholds \(2^{480}\) and \(2^{512}\), the location of the set inside \([2N]\) (the Lean statement bounds \(\ell(N)\) only), and the limiting coefficient. [Lean theorem](../../../ErdosSwarm/Erdos530Gap78/Main78.lean) · [Lean plan](../../../ErdosSwarm/Erdos530Gap78/PLAN.md) · [Graph exponential moment, §5](../upper-threshold/NOTES.md) · [Grid certificate](../grid-certificate-78/NOTES.md)

## 1. The weight of a repeated distance

Use the initial cover, graph refinement and incidence lemma of the unsigned-distance proof. We recall the inputs to the calculation. For a target of size at least \(k=\lceil(1-\tau)m\rceil\), the refinement records \(F\) and a graph on \(U\) disjoint from \(F\), with the target contained in \(F\cup U\). Choose a Sidon seed \(S\) from the target in \(U\) of size \(k-|F|\). Then \(|S|\le m\) and \(|F|\le32A_0m^{7/8}\). The two transcript counts give \(B_m\) above. The first stage uses the Phal–Gemini fingerprint. [Construction and counts, §1](../upper-new-cover/NOTES.md) · [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

Set \(s=7999/1000\), \(\varepsilon=1/1250\). Suppose there are at least \(\lceil(s+\varepsilon)\tau m\rceil\) outsiders in \(U\setminus S\) and take a set of that size. The incidence lemma supplies a subset \(B\) of size \(b=\lceil s\tau m\rceil\), and discards at most \(D_0m^{15/8}\) incidences in \(B\times S\). Here \((b_*,h_0,D_0)=(1/3,18,183)\) at \(R=32\) and \((1/10,12,49)\) at \(R=100\). Indeed the starting size is at most \(b_*m\), and fewer than \(\varepsilon\tau m\) vertices are set aside since \(R[3b_*(1+b_*)]^2/h_0^4<\varepsilon\). Each remaining unsigned distance avoids the positive differences of \(S\) and occurs at most twice. For each \(x\in B\) that participates in a double occurrence, one isometry \(g_x\) works for all its partners. The partner of \((x,a)\) is \((g_x(a),g_x(x))\) in \(B\times S\). In particular \(g_x(x)\in S\). At a vertex without a double occurrence choose the identity. [Incidence lemma and constants, §§1–3](../upper-new-cover/NOTES.md)

Use coordinates \(u_x=R(x-1/2)/M\) and conjugate each isometry into these coordinates. Put \(\nu=(\tau m)^{-1}\sum_{a\in S}\delta_{u_a}\). Its mass is at least \(A=R-1-10^{-5}\), since \(32A_0R m^{-1/8}<10^{-5}\). With \(q=24, H=5, \beta=3/10\), define
\[
 W(d)=\frac{1-\beta}{H}(1-|d|/H)_+
                  +\beta q(1-q|d|)_+.
\]
This even kernel has integral one. The left endpoint profile at \(j/2\), for \(j=0,\ldots,8\), has heights
\[
 (1000,650,463,330,228,146,77,16,0)/1000.
\]
Interpolate linearly and extend by zero beyond 4. On \([0,R]\) let \(\psi\) be the sum of this profile and its reflection. The supports are disjoint and \(0\le\psi\le1\).

For an outsider at \(t\), a seed point at \(y\), and its assigned isometry \(g\), give the incidence the score
\[
 L(t,y;g)=
 \begin{cases}
 \tfrac12 W(y-t)[1+\psi(t)-\psi(g(y))], &g(y)\in[0,R],\\
 W(y-t), &g(y)\notin[0,R].
 \end{cases}                                                     \tag{1}
\]
A singleton costs at most \(W\). For a double occurrence the two transported seed points are the two partner outsiders. Their scores add to exactly \(W\), since the two differences of profile heights cancel. An incidence whose transported seed point lies outside the host can only be a singleton. The earlier row scores each incidence at \(W/2+v\), with \(v=\min(W/2,c)\), and pays for both copies of \(v\) on a repeated distance. It then bounds every translated endpoint profile using one charge vector per center. Equation (1) spends exactly the distance budget on each repeated pair. Section 2 chooses charges separately for blocks of translations. The incidence multiplicity bound and the mesh spacing \(1/24\) suffice for both arguments. [Earlier charging and envelope bounds, §§3–4](../upper-new-cover/NOTES.md)

Write \(D\) for the positive differences of \(S\), \(Q=\sum_{d\ge1,\,d\notin D} W(Rd/M)\), and \(E_W(\nu)=\iint W(y-y')\,d\nu(y)d\nu(y')\). The sum of (1) over all incidences is at most \(Q+D_0W(0)m^{15/8}\). Each positive difference of the Sidon seed has exactly two orders in its energy. The right-endpoint sum of the decreasing kernel over all positive integer distances is at most \(M/(2R)\). Thus
\[
 \frac{2Q}{(\tau m)^2}\le R-E_W(\nu)+\frac{|S|W(0)}{(\tau m)^2}.
\]
Multiply the incidence bound by \(2/(\tau m)^2\) and use \(s\le b/(\tau m)\), \(L\ge0\). The average over \(x\in B\) satisfies
\[
 \frac1b\sum_{x\in B}\left(E_W(\nu)+2s\int L(u_x,y;g_x)\,d\nu(y)\right)
 \le R+R^2W(0)(m^{-1}+2D_0m^{-1/8})<R+14/1000.                 \tag{2}
\]
The last comparison is rational at \(m=2^{240}\), and its error decreases thereafter.

## 2. A lower bound at every center

We prove the reverse strict inequality for each summand of (2), for any nonnegative finite atomic measure in the host of mass at least \(A\), and any real isometry \(g\) with \(g(t)\in[0,R]\). Round every coordinate \(y\), including \(t\), to the index \(j=\lfloor qy+V\rfloor\) using one uniform \(V\in[0,1)\). Let \(i\) be the rounded center. For each pair, the rounded difference takes the two neighboring mesh values with the linear interpolation probabilities, by uniformity of the fractional part after adding \(V\). The knots of \(W\) lie on this mesh. Thus its expected rounded weight is its original weight, and expected grid energy equals \(E_W(\nu)\). [Common rounding identity, §4](../upper-new-cover/NOTES.md)

Put \(w_d=W(d/q)\). A lower value for \(\psi(t)\) at node \(i\) is \(f_i=\min_{|j-i|\le1}\psi(j/q)\), taking only host nodes. The interval \(g([t-H,t+H])\) meets at most one endpoint profile, since \(R-8>2H\). If it meets neither, the node score is \(w_{|j-i|}(1+f_i)/2\). Otherwise let \(a\) be the preimage of the relevant endpoint. For a profile extending rightward from \(a\), take \(k=\lfloor qa\rfloor\) and \(r=j-k\). For a leftward profile take \(k=\lceil qa\rceil\) and \(r=k-j\). Since \(g(t)\) lies in the host, \(k\le i\) in the first case and \(k\ge i\) in the second.

If \(r<0\), the seed point is exterior to this endpoint after transport. For example \(y\ge a\) implies \(j\ge\lfloor qa\rfloor\), and \(y\le a\) implies \(j\le\lceil qa\rceil\). Pay the full node weight there. For \(r\ge0\) and an interior image, \(q|y-a|\ge r-2\) by the definitions of the floor and ceiling. Define \(e_r\) as the left profile at \(\max(0,r-2)/q\), with its zero extension. Then \(\psi(g(y))\le e_r\) on the support of \(W(y-t)\). A lower node score is \(w_{|j-i|}(1+f_i-e_r)/2\). This score is also valid if an exterior point rounds to \(r\ge0\). At physical distances at least \(H\), the rounded weight is zero. For each fixed \(y\), the chosen node coefficient is always at most the true coefficient multiplying \(W(y-t)\) in (1). Taking expectation of the nonnegative node weight times this lower coefficient gives at most \(L(t,y;g)\).

The finite test groups integer peaks into intervals. If the possible \(r\)'s at node \(j\) range from \(l\) to \(h\), use the full weight for \(h<0\), and otherwise use the upper profile \(e_{\max(0,l)}\). This follows from monotonicity on the inward side. Peaks at distance greater than \(qH+\operatorname{len}(e)\) from \(i\) are covered by the row for zero profile, since all nonzero kernel weights then see zero profile or an exterior image. Grid reflection \(j\mapsto Rq-j\) covers the second half of the centers and interchanges the two orientations.

For one such row let \(Z_j\) be \(s\) times its lower node score, and \(G_{jk}=w_{|j-k|}\). The broad tent matrix is a positive multiple of the Gram matrix of the indicators of the integer intervals \([j,j+qH)\), and the narrow tent contributes \(\beta q\,\mathrm{Id}\). For any charge vector \(a\), let \(l=\min_j[(Ga)_j+Z_j]\). If \(l>0\), every nonnegative rounded mass vector \(u\) of mass at least \(A\) satisfies
\[
 u^TGu+2Z^Tu\ \ge\ 2Al-a^TGa.                                  \tag{3}
\]
Expand the quadratic at \(a\) and use \((u-a)^TG(u-a)\ge0\).

The checker floors \(Z_j\) to multiples of \(2^{-24}\) and rounds proposed charges to the same mesh. For each certified block it verifies \(2Al-a^TGa>R+15/1000\) by integer and rational arithmetic. It subdivides a block whenever its charges do not certify the whole block. Every center, both orientations, and all admissible integer peaks are included, together with the row for zero profile. The expectation of (3) therefore gives a value exceeding \(R+14/1000\) in (2). This contradiction proves \(|U\setminus S|<(s+\varepsilon)\tau m\). Consequently
\[
 |F\cup U|=k+|U\setminus S| < (1+(s+\varepsilon-1)\tau)m+1
 \le (1+7\tau)m,
\]
where \(s+\varepsilon-1+R/m<7\). Retain the transcripts satisfying this size bound. Every large target follows one of them, proving Theorem 1.

## 3. Deletion at the crossover of the two size bounds

Write \(\sigma=1/R\), \(b=7\sigma\), \(\lambda_*=b/96\), and \(\lambda_0=4\cdot10^{-6}\). To obtain an exact-size host, retain each integer of \([M]\) with probability \(q_0=1-\delta\), where \(M=\lfloor N/q_0\rfloor\). Here \(N\le M\le2N\). Apply the refined-graph theorem inside each output of Theorem 1. It covers its Sidon subsets by pairs with record size at most \(f_m m\), \(f_m=64m^{-5/32}\), and graph \(G'\) on a remaining vertex set \(U'\). The log number of pairs per output, divided by \(m\), is at most \(24m^{-5/32}(1+\frac5{16}\log m)\). Put \(\alpha=\alpha(G')\). The interval bound gives \(\alpha/m\le1+d_m\), \(d_m=52m^{-1/8}\). For \(\lambda_0\le\lambda\le1/100\), if \(\alpha/m\ge1-\lambda\) then \(|U'|/m\le1+96\lambda\). The outer cover always gives \(|U'|/m\le1+b\). [Refined-graph Theorem 5 and interval bound, §§3–5](../upper-deletion-constant/NOTES.md)

Let \(Y\) be the record size plus the independence number of the retained subgraph. The sharp graph mean gives
\[
 \mathbb EY/m \le f_m+q_0^2\alpha/m+q_0\delta |U'|/m .
\]
In both rows \(\lambda_0<\lambda_*<1/100\). If \(\alpha/m\ge1-\lambda_0\), the last two terms are at most \(H_0=q_0+q_0^2d_m+96q_0\delta\lambda_0\). If \(\alpha/m\le1-\lambda_*\), they are at most \(H_*=q_0+q_0(96\delta-q_0)\lambda_*\) by the outer bound. In between, use \(\lambda=1-\alpha/m\). The bound \(q_0+q_0(96\delta-q_0)\lambda\) is affine and its values at the two endpoints are at most \(H_0\) and \(H_*\), respectively. This gives \(\mathbb EY/m\le f_m+\max(H_0,H_*)\) throughout. [Graph mean and concentration, Lemmas 3–4](../upper-deletion-constant/NOTES.md)

All entries in the table are exact. The last column is the strict upper bound on the largest Sidon subset size divided by \(\sqrt N\) produced by this cover.

| \(R\) | \(N\) at least | \(\delta\) | \(z\) | Upper bound |
|---:|---:|---:|---:|---:|
| 32 | \(2^{512}\) | 0.037380 | 0.000369 | \(79/80\) |
| 32 | \(2^{720}\) | 0.036925 | 0.000006 | \(77/78\) |
| 100 | \(2^{512}\) | 0.010120 | 0.000115 | \(201/202\) |
| 100 | \(2^{720}\) | 0.010008 | 0.0000025 | \(199/200\) |

At \(R=100\) the earlier initial cover already gives \(199/200\) at \(2^{512}\) through its smaller transcript count. [Earlier one-percent row, §5](../upper-deletion-constant/NOTES.md)

For each row, the checker verifies \(f_m+\max(H_0,H_*)+z<1-\sigma\), \(0<z\le2(1+b)\delta\), and
\[
 B_m+24m^{-5/32}(1+\tfrac5{16}\log m)+3(\log m)/m
       <\frac{z^2}{4(1+b)\delta}.
\]
It suffices to bound the errors at \(m=2^P\), \(P=256\) or \(360\). The powers times logarithms decrease in this range by differentiation, as does \((1+\log(v/32))/v\) for \(v=m^{1/8}>32\). Use \(1/2\le\log2<7/10\), \((3240000R)^{1/3}<1024\), and \((2P\log2)^{4/3}<4096\). The term \(3\log m\) pays for \(\log(M+1)\).

Lemma 4 and a union bound now give probability less than \(1/(M+1)\) for any of the pairs to reach \((1-\sigma)m\). The binomial distribution of the total number retained has a mode at \(N\), since \(N<(M+1)q_0<N+1\), so exact size \(N\) has probability at least \(1/(M+1)\). Choose such an outcome avoiding all the bad pairs. Every Sidon set reaching the threshold would be covered by one of them. The squared comparisons \((1-\sigma)^2<q_0(1-1/d)^2\), with \(d\) the denominator in the table, and \(q_0M\le N\) prove the finite bounds.

At \(N\ge2^{480}\) the \(R=32\) cover is already available. Use the original interval refinement inside each output, whose record has size at most \(64m^{3/4}\), whose graph has \(\alpha/m\le1+52m^{-1/8}\), and whose log transcript count is at most \(96m^{3/4}\log m\). Take \(\delta=0.040490\) and \(z=0.000739\). The mean divided by \(m\) is at most \(64m^{-1/4}+q_0^2(1+52m^{-1/8})+q_0\delta(1+b)\). At \(m_0=2^{240}\) this bound plus \(z\) is less than \(31/32\), and \(B_m+96m^{-1/4}\log m+3(\log m)/m<z^2/[4(1+b)\delta]\) by the same monotonicity and rational estimates. The exact-size argument gives \(90/91\) since \((31/32)^2<q_0(90/91)^2\). [Original interval refinement and sharp mean, §3](../upper-deletion-constant/NOTES.md)

For the limiting claim at \(R=32\), the equation \(H_*=31/32\) reduces to the polynomial in Theorem 2. Its root \(q_*\) lies between 0.96308683 and 0.96308684. For \(q_0\) just below this root, \(H_*<31/32\) by monotonicity and \(q_0+96q_0(1-q_0)\lambda_0<31/32\) by the same bracket. The remaining errors and normalized log counts tend to zero. Choose a sufficiently small fixed positive \(z\), apply the same union bound for large \(N\), and then let \(q_0\uparrow q_*\). This proves Theorem 2.

## Reproduction and the remaining loss

From the repository root run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-smaller-k2/check.py
~~~

The command uses Python 3.10 or later, NumPy and SciPy. The checker uses the accepted integer tent-product recurrence. NumPy proposes charges by projected gradient. A proposal contributes to the proof only after passing (3) exactly. A partial replay can select, for example, `--row 32 --centers 0 12`. The full run checked 385 centers and 14,550 blocks at \(R=32\), then 1,201 centers and 49,175 blocks at \(R=100\), together with one zero-profile row per center. [Checker](check.py) · [Integer tent recurrence](../upper-new-cover/check.py)

Two rational primal witnesses locate a loss in the local test. At \(R=32\), \(t=1/2\), \(g(y)=y+1/24\), the checker constructs nonnegative masses totaling 31 on the interior grid nodes. Giving every interior incidence half the weight yields \(E_W+2s\int L<31.9\) at \(s=7.999\). With the profile in (1), another such measure gives a value below 31.99 at \(s=7\). Thus endpoint allocation matters at the certified row, and simply lowering \(s\) to the value needed for \(K=6\) fails this fixed-kernel test even before the rounding loss. These are obstructions for unrestricted grid masses. The lower bound on the container coefficient from actual lifted Singer sections is \(1/(1-\tau)\). [Lifted sections, §6](../upper-large-deficit/NOTES.md) · [Bailleul and Riblet, Singer covering lemma](https://arxiv.org/abs/2605.03181)

The offline literature comparison used Phal and Gemini for the upper-bound framework and Bailleul and Riblet for the Singer comparison. The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. A broader literature and priority check remains open. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
