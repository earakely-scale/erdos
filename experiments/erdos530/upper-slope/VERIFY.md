# Independent verification of the Erdős #530 endpoint-weighted bound

Theorem 1 at commit `4f55a91` holds. Let \(\ell(N)\) be the guaranteed size of a Sidon subset of an \(N\)-element set of reals. I obtain

\[
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}
 \le \sqrt{224901/256000}<0.93729373 .
\]

All four finite bounds hold with the strict inequalities and integer cutoffs in the paper. In particular, for **every \(N\ge2^{448}\)** some \(N\)-element subset of \([2N]\) has all its Sidon subsets smaller than \(0.94\sqrt N\). These results have paper proofs with an exhaustive integer certificate. The corresponding Lean theorem currently cited by the paper proves the coefficient \(74/75\) for \(N\ge2^{512}\). [Paper checked](NOTES.md) · [Independent verifier](verify_slope.py) · [Lean statement](../../../ErdosSwarm/Erdos530Gap75/Main512.lean)

## The outer cover in Theorem 2

**The seed graph and both record counts hold.** Put \(m=\sqrt M\). Since a Sidon set has unique nonzero signed differences, collisions of sums in \(T+U\) consist of \(hu\) diagonal collisions and two for each edge in \(U\). Cauchy–Schwarz gives average degree at least \(h^2u/(2M)-h\), hence at least \(h^2u/(4M)\) while \(u\ge4M/h\). A positive query removes that many neighbors. Up to the last positive query at least one vertex remains, so the number of positives is at most \(1+(4M/h^2)\log M\). All discarded neighbors lie outside the target. The seed and the set of positive vertices determine the transcript under the fixed query order. For \(h=\lceil m^{7/8}\rceil\), this gives the stated count and the size \(h+y_0+4M/h\le6m^{9/8}\) for large \(m\) and at all four cutoffs.

The five-rule bounds depend on the actual input size \(n\). Rules 1–2 record at most \(2n/L\) vertices by removals, rules 3–4 at most \(4n/L\) by the \(2nL\) edge insertions, and rule 5 at most \(6n/L\) by the \(6nL^2\) triple insertions. A query is positive precisely when its queried set lies in the final record \(F\subset I\). Thus \(F\) determines the output, including when \(n/m\) grows. At level \(L_1=\lceil m^{1/4}\rceil\) this gives \(|F|/m\le72m^{-1/8}\). [Refinement rules and insertion counts](../upper-canonical-deletion/NOTES.md) · [Record and multiplicity bounds](../upper-sharper-threshold/NOTES.md)

For \(n\le n_0\), at most \(n_0L^3/4\) quadruples are active. Each of at most \(2n_0L^2/3\) stored triples has at most three completions. Hence \(Q_4=n_0L^3\) bounds the edge-free quadruples for \(L\ge3\). The other quadruples can be counted through at most \(n_0L/2\) edges with at most \(3n_0\) completions each. The resulting sum energy is at most \(2n_0^2+4n_0+12(Q_4+3n_0^2L/2)\le39n_0^2L\) when \(L^2\le n_0\). Cauchy–Schwarz over the sums \(2a\) gives \(P^2\le39n_0^3L\) for the actual progression count. For independent \(S\), repeated positive differences give either disjoint comparisons (two per quadruple) or progressions (at most \(|S|+Q_4\)). Thus \(V_S\le4Q_4\). A matching of equal-sum or equal-difference pairs has at most \(L^2+2L-2\) members by the active-pair and stored-triple thresholds. Difference paths split into two matchings, and an ordered sum has at most one diagonal. This gives \(J=3L^2\), or \(J=2\) for a Sidon seed. [Energy and excess count](../upper-deletion-sharper/NOTES.md) · [Matching argument](../upper-sharper-threshold/NOTES.md)

**The asymptotic \(2/c\) and finite \(4m\) covers follow.** Choose \(|S|=\lceil cm\rceil-|F|\) from the target outside \(F\). With \(H=m^{5/8}\), \(|B'|=O_c(m)\) and \(J=2\), each term of (1) is \(o(m^2)\), using \(Q_4\le48m^{15/8}\) and \(P\le160m^{29/16}\). Each surviving distance has at most two incidences and avoids the \(\binom{|S|}{2}\) distinct seed distances. Taking \(\lceil(2/c-c+\epsilon)m\rceil\) outsiders if available makes (2) imply \(2-c^2+c\epsilon\le2-c^2\) in the limit. This argument applies to any violating sequence of targets, giving the uniform size bound. The first seed, its graph record and the refinement record have total logarithmic cost \(o(m)\). For \(c=4/5\), \(|S|\ge3m/4\) and \(|F|+|S|\le m\). With \(\lceil3m\rceil\) outsiders the left of (2) is at least \(9m^2/4\), while the right is smaller by (3). The verifier evaluates (3) directly from (1) at every cutoff.

The earlier even-seed example counts odd \(x\) for which \(T\cup\{x\}\) is Sidon. A collision then requires \(2x=a+b\) with \(a,b\in T\), leaving a one-step container of order \(M\). The two reductions here can exclude pairs of vertices and can query further points of the target. This accounts for the different container size in Theorem 2. [Even-seed obstruction, §6](../upper-large-deficit/NOTES.md)

## The isometries and distance weights in Lemma 3

**The inverse-closed list gives the same partner in both directions.** For distinct integer isometries \(g_1,g_2\), the points common to their seed images count a nonzero difference or a sum in \(S\), so there are at most \(J\). Mark \(\lceil H\rceil\) outsiders for each heavy map. Cauchy–Schwarz on mark multiplicities and \(2|B'|J\le H^2\) bound the number of heavy maps by \(2|B'|/H\). Inverse closure doubles this at most. Removing outsiders in two listed images costs at most \(8|B'|^2J|S|/H^2\) incidences. An outsider that survives has at most one listed map sending it into \(S\), since the inverse of each such map has an image containing it.

There are at most \(|B'|L\) graph edges incident to outsiders. Remove edge incidences, comparisons with a seed distance, and bad comparisons between two incidences. Shared endpoints give progressions. A four-set is edge-free, has an edge prescribing at most \(3J\) seed completions, or has a crossed edge. For a fixed crossed edge and sign the isometry is fixed. An unlisted map has fewer than \(H\) seed points mapping to outsiders. Reversing the comparison treats the other crossed edge. Allowing both discarded incidences and both signs costs at most \(8H\) per edge here. With at most 24 orderings of a four-set and six of a progression, the two comparison counts fit within \(100Q_4+300|B'|LJ+48P\). This recovers (1) with its stated parameters. [Distance packing, equation (7)](../upper-deletion-sharper/NOTES.md)

For surviving equal-distance incidences \((x,a),(y,c)\), the listed map sends \((x,a)\) to \((c,y)\). Its inverse sends \((y,c)\) to \((a,x)\). Uniqueness at each outsider identifies these maps with \(g_x,g_y\). The two transfer terms in (4) sum to zero by evenness of \(V\). A single incidence costs at most \(2W\) and every incidence weight is nonnegative. The available distance weight is at most \(2\sum_{d\ge1}W(Rd/M)\le M/R\) by right rectangles. Restoring the lost incidences, seed repetitions and seed diagonal costs \((2D+2V_S+|S|)W(0)\). Multiplication by \(R^2/m^2\) gives (5), also for outsiders assigned no map.

## Rounding and the certificate in Lemma 4

**The continuous inequality follows from (8)–(9).** A common uniform phase gives the two adjacent rounded differences with the probabilities of linear interpolation. This applies to each \(W\) and \(V\) term with its original \(p_R\) factors held fixed. Coincident rounded atoms simply add their masses. Reflecting all labels and coordinates lets us take \(i\le n/2\). The original center has mesh distance to the nearer end at most \(i+1\), giving \(p_R(y)\ge h_i\). The symmetry of \(p_R\), including its extension by zero, permits reflection of the output of a decreasing map. After these changes all preimages of label \(j\) map into \([j+t,j+t+1]\) for one real \(t\). Taking \(l=\lfloor t\rfloor\) includes every such image in \([j+l,j+l+2]\). Maximizing the left and right endpoint weights on that closed cell gives \(H_{j+l}/e^2\) in (7), including a cell that touches 0 or \(n\) at only one endpoint. The two pulses are disjoint for \(n\ge320\).

Summing the discrete tent gives \(\sum_jK_j=1\). Linear interpolation therefore gives \(\int W=1\), and \(0\le V\le W\) follows from the nodal inequalities. The wide tent is a Gram matrix of all length-\(k\) integer windows, so \(K\succeq a\,\mathrm{Id}\). For a block of centers the farther endpoint gives the minima of \(K,B\), the nearest point gives the maximum of \(B\), and \(h_i\) is smallest at the right endpoint. These bounds apply simultaneously throughout the block. For rounded node masses multiplied by \(d\), expand \((z-c)^TK(z-c)\). Since \(z_j\ge0\), (8) supplies the linear term \(2\sum z_j\) using the lower kernel and center envelopes. With \(v_j=B_j^+H_{j+l}/e^2\), the remaining square satisfies

\[
 a(z_j-c_j)^2-dv_jz_j\ \ge\ -dv_jc_j-d^2v_j^2/(4a).
\]

Consequently (9) pays the full transformed-point penalty, including the zero penalty of an absent map. Dividing by \(d\) and taking the rounding expectation proves (6).

**The replay covers every center and shift.** I wrote a second verifier using integer charges \(C_j=118203\,c_j\). It proposes charges by 25 projected residual updates, then evaluates (8) afresh using two box sums. The energy in (9) is computed as the sum of squares of node charges and of window sums, with the two coefficients of the Gram representation. Let \(D_K=16k^2\), \(\sigma=D_Ke^2\), \(b_j=D_KB_j^+\) and \(H=H_{j+l}\) in each summand. Since \(\sigma=256\cdot123\cdot118203\) and \(d/(4a)=256\), the exact shift price is

\[
 \frac{256}{\sigma^2}
 \left(123\sum_j b_j C_j H+\sum_j (b_j H)^2\right).
\]

Full integer correlation takes the maximum with both terms at the same shift. Trimming the zero transfer weights shifts the origin of \(l\), which ranges over all integers. When the active support has diameter less than \(n-2e\), a shift can meet only one pulse and the two single-pulse maxima suffice. The script bounds every fixed-width intermediate before the run and accumulates squared-norm subtotals as Python integers. It also compares the correlation against literal shifts in four examples that include the pulse-separation boundary. [Verifier](verify_slope.py)

The independent run certified **426,981 reflected pairs**, using 48,594 witnesses including **1,861 extensible singletons**. The smallest block gain was \(6164312588474818811/25367444157717918720>0.243000932\) at \(n=348,\ i=66,67\), above the required \(0.243\). Enumeration by the two arm lengths independently checks coverage of every admissible pair in the clipped square. I also ran the submitted checker and reproduced its 40,380 witnesses. [Submitted grid calculation](grid.py)

At each arm of length \(C=1860\), the verifier checks that the \(k\) nodes on either side of its midpoint have charge one, with zero local kernels there. Inserting any number of unit nodes at that cut preserves all old potentials. Each new node sees a full kernel of unit charges and has potential \(\sum K_j=1\). Energy \(c^TKc\) and length \(n\) therefore increase by exactly the same integer. The positive center bound stays fixed. The active transfer weights and their charges stay together, and the two endpoint pulses are already too far apart to meet them simultaneously. Translation of that support and further separation of the pulses preserve the maximum price. The verifier checks all \((i,C)\), including totals outside the progression \(4\mid n\), and checks both cuts at \((C,C)\). This extends the certificate to arbitrary arm lengths before imposing \(4\mid n\).

## Terminal width and the limiting coefficient

**Theorem 5 holds at both levels.** For a maximum independent set, the seed window inequality with \(D_0=\epsilon M\) and \(V_S=O(mL^3)=o(m^2)\) gives \(x\le1\) after taking the two limits. For \(L=\lceil m^{1/8}\rceil,\ H=m^{3/4}\), we have \(J=O(m^{1/4})\), \(Q_4=O(m^{11/8})\), \(P=O(m^{25/16})\), \(mJ/H^2=o(1)\) and \(LH/m=o(1)\). Thus (1) is \(o(m^2)\) for \(O(m)\) outsiders. The estimates improve at \(L\asymp m^{1/16}\). [Seed window, equation (5)](../upper-deletion-sharper/NOTES.md)

For \(0<b<t,\ b\le1\), take \(\lceil bm\rceil\) outsiders. The radius grid has spacing \(4/320\), so the radius nearest \(1/b\) satisfies \(R\ge1\) and \(|R-1/b|\le\rho=1/160\). Apply (6) to \(\mu/v\), \(v=Rb\), multiply by \(v^2\) and average. Nonnegativity of the weights and \(R|B'|/m\ge v\) allow (5) as the upper bound. Subtracting \(R\) from the lower bound and dividing by \(vR\) gives

\[
 \beta b-2(1-x)-(v-1)^2/v,\qquad
 (v-1)^2/(vb)=(R-1/b)^2/R\le\rho^2 .
\]

At \(t>1\) use \(b=R=1\) to get \(2(1-x)\ge\beta\), impossible for \(x\ge q\). At \(0<t\le1\) take \(b\uparrow t\). At \(t=0\) use \(x\le1\). This gives \(x+\delta t\le1\) on the claimed range, with \(2\delta=\beta-\rho^2=31099/128000,\ s=1/\delta,\ q=1-\delta\).

For any fixed \(q<\kappa<1\), the outer cover has bounded normalized size, the final record is \(o(m)\), and the logarithm of the number of outputs is \(o(m)\). Every limit point of retained pairs has \(x\ge\kappa\). Boundedness of both parameters then gives width at most \(1+o(1)\) uniformly by subsequence contradiction. The positive deletion-tail gap tends to \(\kappa-q\). The exact-size argument below gives \(\limsup\ell(N)/\sqrt N\le\kappa/\sqrt q\). Taking \(\kappa\downarrow q\) gives the limiting bound. Exact squaring places \(\sqrt q\) strictly between \(0.93729372730750\) and \(0.93729372730751\).

## Finite widths, deletion and exact host size

**Equations (11) and (12) hold throughout all four rows.** The final record fraction is at most \(f=48m^{-1/8}\). A retained graph has \(x\ge\kappa-f\ge q+\eta\). At \(D_0=\eta M/2\), the bound \((4m+8Q_4)/m^2\le\eta^2/4\) in the seed window gives \(x\le1+\eta/2\). Thus \(\lambda=1-x+\eta\) lies in \([\eta/2,\delta]\). If \(t\ge s\lambda\), there are \(\lceil bm\rceil\) outsiders for \(b=s\lambda\). Now \(1\le R\le R_*=2\delta/\eta+\rho\), \(v\ge1-\rho\), and \(v+R/m\le2\) absorbs the ceiling in \(|B'|\le2m/R\).

With \(w=m^{1/16}\), insert this outsider bound, \(|S|\le2m,\ L\le2w^2,\ J\le12w^4,\ H=w^{12},\ Q_4\le32w^{22},\ P\le80w^{25}\) directly into (1). Multiplication of \(2D+8Q_4+2m\) by \(W(0)R^2/m^2\), with \(W(0)=9410/93\), reproduces all three coefficients of (11). In particular the quadruples contribute \(208Q_4\), and the heavy-map term loses both powers of \(R\). The scaled lower bound exceeds \(R\) by at least \(2\eta vR\) since \((\beta-\rho^2)b-2(1-x)=2\eta\). With \(A(R)=2\eta(1-\rho)R\), the table verifies \(E(R)<A(R)\) at both endpoints. Convexity of \(E-A\) gives the contradiction on the whole interval and proves \(x+\delta t<1+\eta\).

| All \(N\) from | \(c\) | Outer \(D/m^2\) below | \(E(1)/A(1)\) below | \(E(R_*)/A(R_*)\) below | \(K/D_*\) below |
|---:|---:|---:|---:|---:|---:|
| \(2^{384}\) | 0.95 | 0.000290029 | 0.070620 | 0.070620 | 0.632349 |
| \(2^{448}\) | 0.94 | 0.000018122 | 0.019421 | 0.019421 | 0.886092 |
| \(2^{512}\) | 0.938 | 0.000001133 | 0.004669 | 0.004669 | 0.932346 |
| \(2^{768}\) | 0.9373 | 0.000000001 | 0.000008 | 0.000008 | 0.265703 |

The entries are independently rounded upward from fractions, using the paper's four \(\gamma\)'s and \(\log2<7/10\). The two incidence columns round alike at this precision. For the deletion step, the graph moment lemma gives \(A_y^{\alpha-T}B_y^T\) for an upper bound, where \(T=|U|-\alpha\). Bernoulli's inequality and \(1-\delta^2=q(1+\delta)\) give \(B_y\le A_y^{1+\delta}\), hence the moment is at most \(A_y^{(1+\eta)m}\). For \(y=\exp u,\ u\ge0\), the log of \(A_y\) has slope \(q\) at zero and second derivative \(p_u(1-p_u)\le q\delta\) because \(p_u\ge q>1/2\). The tilt \(u=z/[q\delta(1+\eta)]\) gives the stated \(D_*=z^2/[2q\delta(1+\eta)]\), where a surviving target requires at least \((\kappa-f)m\) surviving independent vertices and \(z=\kappa-f-q(1+\eta)>0\). [Graph moment lemma](../upper-threshold/NOTES.md) · [Finite deletion argument](../upper-sharper-threshold/NOTES.md)

For (12), the verifier adds the seed cost from \(\binom Mh\le(\mathrm eM/h)^h\), the graph answers \((1+y_0)\log M/m\), the two refinement costs and the mode cost \(2\log M/m\). Weighting the binomial sum for a refinement record by \((12/L)^{|F|}\) gives the factor \(1+\log(L/12)\) at \(L\ge12\). In units of \(m^{-1/8}\), the three constant terms sum to \(2+72+48=122\) and the log-\(m\) coefficients sum to \(2(9/8)+72/4+48/8=105/4\). The remaining terms are \((4/m+4m^{-3/4}\log M)\log M\). All these normalized costs decrease in the stated range, using \(\log m>8\) and the derivative of \(m^{-a}(\log m)^j\). The normalized seed-size condition improves by the same test. The incidence and window errors decrease as inverse powers of \(w\), and \(D_*\) increases as \(f\) decreases. This justifies using the row endpoints for every larger \(m\).

For any integer \(N\) in a row, \(M=\lfloor N/q\rfloor\) satisfies \(N\le M\le2N\), \(m=\sqrt M\ge2^{b/2}\), and \(N<(M+1)q\le N+q<N+1\). The adjacent binomial mass ratios put the mode at \(N\), with mass at least \(1/(M+1)\). Since \(K<D_*\) includes the mode cost, the probability of any surviving target is strictly smaller. Some host of exactly \(N\) points therefore has maximum Sidon size at most \(\lceil\kappa m\rceil-1<\kappa m\le c\sqrt N\). The last inequality uses the exact row check \(\kappa^2\le c^2q\).

## The lifted-fibre obstruction in Proposition 6

**The claimed slope floor holds for this terminal-pair inequality.** A Singer set of size \(r+1\) in \(\mathbb Z/(r^2+r+1)\) supplies the residues. A translate changes the occupancy of the interval of extra representatives by at most one per unit step. Averaging gives \(|C|=(r+1)M/(r^2+r+1)+O(1)\). One representative from each fibre is Sidon by reduction modulo the modulus. [Singer's lemma in Bailleul–Riblet, §2.1](https://arxiv.org/abs/2605.03181)

Write \(d_a=\lceil1/a^2\rceil\). Every additive quadruple is in one fibre or has two points in each of two fibres, since its unordered residue pairs coincide. A cross-fibre pair admits at most \(d_a^2\) completions. At \(L>d_a\), only within-fibre pairs can trigger rule 4, and each receives a negative answer. Graph degree stays below \(L\) and no triples enter. Once rule 4 stops, each vertex is in at most \((d_a-1)(L^2-1)<L^3\) active quadruples via its same-fibre partners. Thus \(U=C,\ F=\varnothing\). In an independent set every additional point beyond the first in its fibre contributes a consecutive gap equal to one of \(d_a-1\) multiples of the modulus. The multiplicity bound \(3L^2\) at each such gap gives \(r+1\le\alpha\le r+1+3(d_a-1)L^2\). As \(L^2=o(m)\), the limits are \((x,|U|/m)=(a,1/a)\).

It follows that \(t/(1-x)=1+1/a\). At \(a=(\sqrt5-1)/2\) the admissibility condition holds at equality for \(s'=(3+\sqrt5)/2\) and includes this example for every smaller positive \(s'\). Also \(1/a<2\). This proves the slope floor and its coefficient floor \(\sqrt a>0.7861513\). As finite checks, the verifier tests all 132 nonzero differences of a 12-residue set modulo 133 and replays rule 4 at \(M=332,399\). It finds respectively \((|C|,\#\text{edges},\alpha)=(30,2,28),(36,8,29)\). The general proposition follows from the fibre argument above.

## Reproduction and sources

From the repository root, run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-slope/verify_slope.py
scripts/check.sh
~~~

The independent program reads all parameters from its own definitions and uses only Python and NumPy. Both submitted programs, `grid.py` and `check.py`, also passed. On repository base `27b7687`, the repository check passed 9,652 jobs and audited 11,708 theorems against the three permitted axioms. All 17,516 audited library constants were free of `sorry`.

I checked the offline copies for context. Phal and Gemini give the interval fingerprint and random-host upper bound. Bailleul and Riblet give the \(1/(3\sqrt3)\) lower bound. The October 2026 sidon-palomar report is the earliest proof of \(2/(3\sqrt3)\) in those sources, followed by Park's proof. Wider literature and priority could not be checked offline. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
