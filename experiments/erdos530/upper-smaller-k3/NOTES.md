# Matching the two grid shifts on a repeated distance in Erdős #530

Let \(m=\sqrt M\), \([M]=\{1,\ldots,M\}\), and let \(\ell(N)\) be the minimum, over \(N\)-point real sets, of their largest Sidon subset size. Equal sums with repeated summands count in the Sidon condition.

**Theorem 1 (cover).** Let \(m\ge2^{240}\) and \(R\in\{32,100\}\). Put \(K=2999/500=5.998\). There is a family covering every Sidon subset of \([M]\) of size at least \((1-1/R)m\). Each target is contained in one member of size at most \((1+K/R)m\). With \(A_0=5\) at \(R=32\) and \(A_0=2\) at \(R=100\), the logarithm of the number of members, divided by \(m\), is at most
\[
 B_m=2(3240000R)^{1/3}(2\log m)^{4/3}m^{-1/3}
 +2m^{-1}\log m
 +32A_0m^{-1/8}(1+\tfrac18\log m-\log32).
\]

**Theorem 2 (integer hosts).** Put \(\kappa=31/32\), \(\gamma=986629/10^6\), \(q=(\kappa/\gamma)^2\). For every integer \(N\ge\lceil q2^{512}\rceil\), some \(N\)-element subset of \([2N]\) has all its Sidon subsets strictly smaller than \(\gamma\sqrt N\). In particular,
\[
       N\ge2^{512}\quad\Longrightarrow\quad
       \ell(N)<0.986629\sqrt N<\tfrac{74}{75}\sqrt N .
\]
Also,
\[
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}
 \ \le\ \frac{31}{32\sqrt{q_*}}
 \ <\ 0.98662345 ,
 \qquad 575712q_*^2-3609715q_*+2945000=0,\quad 0<q_*<1 .
\]

These are paper proofs with an exact finite certificate. The previous \(K=7\) proof assigns complementary shares of a distance to its two occurrences using a single endpoint profile. Here both occurrences see exactly the same rounded distance. Their shared grid isometry determines which allocation table to use. The earlier cover, the \(77/78\) host at \(2^{512}\), and the Lean theorem at \(102/103\) are the comparison results. [Complementary shares, including the fixed-kernel obstruction](../upper-smaller-k2/NOTES.md) · [Previous finite threshold](../upper-threshold-k7/NOTES.md) · [Lean theorem](../../../ErdosSwarm/Erdos530Gap103/Main.lean)

**Lean status.** Through `import ErdosSwarm`, `ErdosSwarm.Erdos530Gap75.visible_gap_75_720` proves \(\ell(N)<(74/75)\sqrt N\) for the Formal Conjectures function `Erdos530FC.ell` when \(N\ge2^{720}\). The two-stage cover `cover75` uses `grid_lower`, whose kernel-checked certificate gives a grid score above \(32+2/1000\) at \(R=32\). The corollary `ErdosSwarm.Erdos530Limsup.limsup_ell_div_sqrt_le_74_75` gives \(\limsup_{N\to\infty}\ell(N)/\sqrt N\le74/75\). For \(N\ge2^{512}\), `ErdosSwarm.Erdos530Gap75.visible_gap_75` proves the same inequality. Its cover `cover75At512 : Cover75At512` is the one-pass cover at the fixed level \(2^{48}\) of the fixed-level note, which replaces the three-pass cover of §4 with the same width and count, and its pair tail is `pair_tail_75_512`. All three bounds use only `propext`, `Classical.choice` and `Quot.sound`. The finite coefficient \(0.986629\) and the limiting bound below \(0.98662345\) remain paper results. [Finite bound and cover](../../../ErdosSwarm/Erdos530Gap75/Main75.lean) · [Bound at \(2^{512}\)](../../../ErdosSwarm/Erdos530Gap75/Main512.lean) · [Pair tail](../../../ErdosSwarm/Erdos530Gap75/Parameters512.lean) · [Fixed-level cover, paper proof](../upper-fixed-level/NOTES.md) · [Limsup corollary](../../../ErdosSwarm/Erdos530Limsup.lean) · [Lean plan](../../../ErdosSwarm/Erdos530Gap75/PLAN.md)

## 1. The distance budget

Use the initial fingerprint and first graph refinement of the unsigned-distance cover. They give the displayed count \(B_m\), a record \(F\) of size at most \(32A_0m^{7/8}\), and a set \(U\) disjoint from the record. For a covered target take a Sidon seed \(S\) of size \(\lceil(1-1/R)m\rceil-|F|\) inside its independent part in \(U\). In particular \(|S|\le m\). Write \(\tau=1/R\), \(s=6997/1000\), \(\varepsilon=1/1250\). Suppose \(U\setminus S\) contains \(\lceil(s+\varepsilon)\tau m\rceil\) outsiders. Use the incidence lemma on that many outsiders, with parameters
\[
  (b_*,h_0,D_0)=(1/3,18,183)\quad\text{or}\quad(1/10,12,49)
\]
at \(R=32,100\), respectively. The starting size is at most \(b_*m\). The lemma sets aside at most \([3b_*(1+b_*)]^2m/h_0^4<\varepsilon\tau m\) vertices. Keep \(B\) of size \(b=\lceil s\tau m\rceil\) in the remainder. After discarding at most \(D_0m^{15/8}\) incidences of \(B\times S\), every surviving positive unsigned distance avoids the seed differences and occurs at most twice. At each \(x\) involved in a double occurrence there is one isometry \(g_x\). The partner of \((x,a)\) is \((g_x(a),g_x(x))=(z,c)\in B\times S\). Uniqueness at \(z\) gives \(g_z=g_x^{-1}\), since the inverse takes the two distinct endpoints back to their partners. At any \(x\) without a double take the identity. [Construction, transcript count and incidence lemma, §§1–2](../upper-new-cover/NOTES.md)

Scale coordinates to \(u_x=R(x-1/2)/M\) in \([0,R]\), conjugate the isometries accordingly, and write \(\nu=(\tau m)^{-1}\sum_{a\in S}\delta_{u_a}\). Its mass is at least \(A=R-1-10^{-5}\), by the bound on \(F\). Write \(T_h(d)=(1-|d|/h)_+/h\). Use the even decreasing unit-integral kernel
\[
 W=\tfrac14 T_{1/16}+\tfrac1{100}(4T_1+2T_2+7T_3+10T_4+5T_5+37T_6+10T_7).
 \tag{1}
\]
Write \(L(t,y;g)\) for the nonnegative incidence score constructed in §§2–3. It is at most \(W(y-t)\le W(0)=2929/700\) and satisfies both estimates below.

1. Scores at the two occurrences of a repeated distance sum to its weight \(W\).
2. For every finite nonnegative atomic \(\nu\) of mass at least \(A\), every \(t\in[0,R]\), and every isometry with \(g(t)\in[0,R]\),
   \[
   E_W(\nu)+2s\int L(t,y;g)\,d\nu(y)>R+1/250,\qquad
   E_W(\nu)=\iint W(y-y')\,d\nu(y)\,d\nu(y'). \tag{2}
   \]

To apply these properties, let \(Q_W\) sum \(W(Rd/M)\) over positive integer distances \(d\) outside the seed differences. Every represented positive difference occurs twice in the ordered seed energy. The decreasing right-endpoint sum over all \(d\ge1\) is at most \(M/(2R)\). Hence
\[
 \frac{2Q_W}{(\tau m)^2}\le R-E_W(\nu)+\frac{|S|W(0)}{(\tau m)^2}.
\]
The surviving scores sum to at most \(Q_W\). Restoring the discarded incidences costs at most \(D_0 W(0)m^{15/8}\). Since \(b\ge s\tau m\), the average of the left side of (2) over \(x\in B\), with \(t=u_x,\ g=g_x\), is at most
\[
 R+R^2W(0)(m^{-1}+2D_0m^{-1/8}).
 \tag{3}
\]
Above \(R\) the error is less than \(0.001461\) at \(R=32\) and \(0.003819\) at \(R=100\), at the stated thresholds. Both errors decrease with \(m\). This contradicts (2). Thus \(|U\setminus S|<(s+\varepsilon)\tau m\). Adding \(|F|+|S|=\lceil(1-\tau)m\rceil\) costs at most one point from the ceiling, and \(s+\varepsilon-1+R/m<5.998\). Retaining the outputs \(F\cup U\) with this size bound gives Theorem 1.

## 2. Rounding an isometry together with its inverse

Write \(Q=16,\ n=QR,\ J=\{0,\ldots,n\}\) and \(r_v(y)=\lfloor Qy+v\rfloor\). Draw \(v\) uniformly on \([0,1)\). For \(g(y)=\sigma y+h,\ \sigma=\pm1\), use the shift
\[
             v'=\{\sigma v-Qh\}
\]
in the image. It is uniform. For the finitely many coordinates under consideration, almost surely
\[
 r_{v'}(g(y))=T(r_v(y)),\qquad
 T(j)=\sigma j-\lfloor\sigma v-Qh\rfloor-\mathbf 1_{\sigma=-1}.
 \tag{4}
\]
This follows by rounding \(\sigma(Qy+v)-\lfloor\sigma v-Qh\rfloor\). In reverse, the shift associated to \(g^{-1}\) and \(v'\) is \(v\), and the integer isometry is \(T^{-1}\). This couples the two scores even when the grids in the physical and image coordinates have different origins.

Let \(I=J\cap T^{-1}(J)\). It contains \(r_v(t)\). Write \(l=|I|-1\). If \(l<n\), these two integer intervals of equal length overlap at one end of each. Number the nodes of the physical host \(J\) starting at its endpoint in \(I\), so \(I=[0,l]\) in this numbering. Use the same convention in the inverse problem. Then \(T\) carries a node \(j\in I\) to node \(l-j\) of the inverse overlap. Indeed it exchanges the ends contributed by the physical and transported intervals. For a one-node overlap both indices are zero.

In physical numbering let \(i,j\) be the rounded outsider and seed point. The table for \(l\) specifies a height \(P_l(i,d)\in[0,1]\) for each \(0\le i\le l\) and signed displacement \(d=j-i\). Write \(w_d=W(d/Q)\). Assign the rounded score \(w_d H_l(i,j)\), where
\[
 H_l(i,j)=
 \begin{cases}
 1,&j>l,\\
 [1+P_l(i,d)-P_l(l-j,d)]/2,&0\le j\le l .
 \end{cases} \tag{5}
\]
In a double the inverse incidence has indices \(l-j,l-i\), hence the **same signed displacement** \(d\). Formula (5) gives \(H_l(i,j)+H_l(l-j,l-i)=1\). If \(l=n\), use the average of \(H_n(i,j)\) and \(H_n(n-i,n-j)\) in the original numbering. Here \(T\) is the identity or reflection of \(J\). For either map the inverse candidate has the averaged share for \((j,i)\), and (5) pairs the two orientations to give sum one.

Define \(L(t,y;g)\) as the expectation of this rounded score. For fixed \(t,y\), the difference of their rounded indices takes the two integers adjacent to \(Q(y-t)\) with the linear interpolation probabilities. All knots of (1) lie on the mesh, so \(\mathbb E w_{r_v(y)-r_v(t)}=W(y-t)\). This gives \(0\le L\le W\). For an actual double, (4) couples its two rounded weights to be equal, and the shares sum to one before taking expectation. This proves property 1. The same interpolation identity preserves the seed energy in expectation.

## 3. The rational certificate

For a rounded seed write \(u\) for its nonnegative vector of node masses in physical numbering. Its total is at least \(A\). Put \(G_{jk}=w_{j-k}\), \(Z_j=s w_{j-i}H_l(i,j)\). The grid matrices of the broad tents are positive multiples of Gram matrices of indicators of integer intervals of lengths \(Qh\), since the overlap is \((Qh-|j-k|)_+\). The narrow tent contributes \(Q\,\mathrm{Id}/4\). For any charges \(c\) and any positive \(\lambda\le\min_j((Gc)_j+Z_j)\), expansion at \(c\) gives
\[
        u^TGu+2Z^Tu\ \ge\ 2A\lambda-c^TGc . \tag{6}
\]
The two tables and the checker prove that the right side exceeds \(R+1/250\) for every \(0\le i\le l\le n\). For full overlap the same bound holds for each orientation, using the reflected mass vector in the second. Taking the expectation over \(v\) proves (2). The rounding shifts may be coupled separately for each isometry because (3) sums expectations of incidence scores.

The six distance bands start at \(|d|=0,12,24,40,56,80\) grid steps. The two rows in each band distinguish \(d\le0\) and \(d>0\). Ordinates have denominator \(2^{14}\). Between tabulated knots take the floor of the linearly interpolated **integer numerator**. Each entry covers an inclusive interval of \(l\)'s. An entry with knots gives heights as a function of \(i\). An entry with radius \(r\) has \(l\ge2r\), with two profiles sampled every eight nodes from its two ends. The first applies at distance \(i<r\) and the second at \(l-i<r\). Their last ordinate gives the common value everywhere else. In each signed band the stored entries are the first profile before its last knot, the second profile before its last knot, and the common last ordinate. The height at an endpoint in a reverse incidence always uses the same table. [Row 32 allocations](allocations-32.json) · [Row 100 allocations](allocations-100.json)

The profiles were found by alternating a search for adverse mass vectors with a linear program in the heights. For fixed masses and an individual overlap, (2) gives a linear inequality in the heights. The proof checks the published integer tables directly. For an interval of possible overlaps at a fixed \(i\), the checker takes a lower bound on the first height and an upper bound on the subtracted height in (5). Exterior nodes get full credit whenever they are exterior throughout. Projected gradient proposes charges in floating point. The checker rounds them to multiples of \(2^{-22}\), multiplies each exact integer tent by two window sums, rounds the lower scores down, and tests (6) with integer arithmetic. When a single vector does not certify the whole interval, it bisects. The disjoint terminal intervals cover the indicated number of center/overlap pairs. With common kernel denominator \(D=100Q\operatorname{lcm}(1^2,\ldots,7^2)\), each integer kernel row sums to at most \(DQ\). The checker bounds the window prefixes, scaled scores and potentials below \(2^{63}\) before using signed 64-bit arrays. The energy dot products and the final comparisons use unbounded integers.

| \(R\) | Pairs \((i,l)\) | Certified intervals | Smallest certified excess above \(R\), rounded down |
|---:|---:|---:|---:|
| 32 | 131,841 | 9,541 | 0.004049 |
| 100 | 1,282,401 | 29,606 | 0.004006 |

## 4. Finite deletion at \(N\ge\lceil q2^{512}\rceil\)

We use the smaller transcript count of the accepted three-pass cover. Take \(R=32,\ M=\lfloor N/q\rfloor,\ m=\sqrt M\), so \(m\ge2^{256}\) and \(N\le M\le2N\). Keep the first two passes and all three sets of graph thresholds from the \(77/78\) proof. In its third pass change the tested outsider fraction to \(t=s/R\) and use (2). All numerical quantities below are checked at \(N_0=\lceil q2^{512}\rceil\), for which \(M=2^{512}\). [Three-pass construction and transcript count, §§1–2](../upper-threshold-k7/NOTES.md) · [Record, packing and incidence estimates, §§2–4](../upper-threshold/NOTES.md)

In that pass \(h=1000,\ \beta=0.26,\ \xi=2^{-74}\), and
\[
   \theta=2\bigl(\beta h/(h^2-2\beta)\bigr)^2,\qquad
   O_3=t+\theta+\xi,\qquad a=\kappa+O_3+\xi<1.187406386.
\]
The side condition \(O_3<\min(\beta,O_2)\) follows from the larger tested fraction \(7.999/R\) of the accepted row. Lowering \(O_3\) increases the positive record bound \(f_3=c_+O_2-c_-O_3\) from that pass. It is at most \(c_+O_2<c_+(0.51)\). The exact inequality \(R c_+(0.51)<10^{-5}\) gives the required seed mass for (2). The count of discarded incidences \(b_m m^2\) in the packing lemma uses \(\beta,h\) and the graph thresholds. These parameters coincide with the accepted pass. Its estimate for the excess in (3) becomes \(R^2W(0)(1/m+2b_m)<2.62\cdot10^{-20}\). Thus (2) proves the new last-pass bound. The first two pass residuals are below \(-0.028\) and \(-0.171\). The normalized transcript counts use \(c_{+,i}O_{i-1}\) in each pass, so all their upper bounds carry over verbatim. The checker reuses the accepted cost calculation and scales its final incidence term by the ratio of the two kernel heights.

Inside each output apply the refined-graph theorem. For a final graph on \(U\), put \(x=\alpha/m,\ u=|U|/m\). Its record fraction is bounded by \(f=64m^{-5/32}\), \(x\le x_0=1+52m^{-1/8}\), and \(u\le a\). For \(\lambda_0=4\cdot10^{-6}\le\lambda\le1/100\), \(x\ge1-\lambda\) also gives
\[
             u<1+95\lambda+1/m. \tag{7}
\]
Indeed the proof counts fewer than \(96\lambda m\) outsiders to a seed of size \(\lceil(1-\lambda)m\rceil\). Keeping the seed term yields (7), as observed in the paper-v3 task t-65d9db2387, entries 10876 and 10892. The number \(T\) of outer transcripts times the uniform upper bound for the number of final pairs per transcript satisfies \(\log((M+1)T)/m<1.4012\cdot10^{-9}\). This includes the three size-tuple factors and the final exact-size factor. [Refined graphs, Theorem 5 and its final inequality](../upper-deletion-constant/NOTES.md#4-recovering-a-size-bound-from-a-large-independent-set) · [Count and monotonicity, §4](../upper-threshold-k7/NOTES.md)

Retain each integer independently with probability \(q\). At \(y=10003/10000\), put \(A_y=1-q+qy\), \(B_y=(1-q)^2+(1-(1-q)^2)y\). The graph exponential moment and Markov's inequality bound a given pair's probability of reaching \(\lceil\kappa m\rceil\), including its record, by \(\exp(-mD)\), where
\[
 D=(\kappa-f)\log y-x\log(A_y^2/B_y)-u\log(B_y/A_y).
\]
Both subtracted logarithms are positive. Put \(\lambda_*=(a-1)/95\in(\lambda_0,1/100)\), \(e=2^{-256}\). When \(x\le1-\lambda_*\), use the corner \((1-\lambda_*,a+e)\). When \(x\ge1-\lambda_0\), use \((x_0,1+95\lambda_0+e)\). Between them (7) at \(\lambda=1-x\) gives the line \(u\le1+95(1-x)+e\). The rate is affine on that line, whose two ends are covered by the two corners. At the two corners \(x\le u\le2x\), so the subtracted terms equal \((2x-u)\log A_y+(u-x)\log B_y\) with nonnegative coefficients. For each of \(y,A_y,B_y\), the fourth and fifth partial sums for \(\log(1+t)\), \(0\le t\le10^{-3}\), give rational lower and upper bounds. At \(N_0\) both resulting lower rates exceed \(1.4094\cdot10^{-9}\). For larger \(m\) the record and interval errors decrease. The earlier pass errors and the normalized count obey the monotonicity in the cited threshold proof. [Graph moment, Lemma 2](../upper-threshold/NOTES.md) · [Exact finite calculation](check.py)

The union of the bad-pair events has probability less than \(1/(M+1)\). The binomial number of survivors has a mode at \(N\), since \(N<(M+1)q<N+1\). The event of exactly \(N\) survivors therefore has probability at least \(1/(M+1)\). Some such host has largest Sidon subset size at most \(\lceil\kappa m\rceil-1<\kappa m\le\gamma\sqrt N\). This proves the finite assertion.

## 5. The limiting coefficient

For any fixed \(b>(s-1)/32\), sufficiently large \(m\) admits the two-stage family of Theorem 1 with width \((1+b)m\) at \(R=32\) and log count \(o(m)\). To see this choose a positive \(\varepsilon'\le1/1250\) with \(s+\varepsilon'-1<32b\). Increase the fixed threshold multiplier \(h_0\) in the incidence lemma until \(32[3b_*(1+b_*)]^2/h_0^4<\varepsilon'\). The discarded-incidence bound is still \(D_0m^{15/8}\) for a fixed \(D_0\), since the term depending on the new multiplier is \(4h_0m^{3/4}|E(G)|\), where \(|E(G)|=O(m^{9/8})\). The error in (3) tends to zero. Theorem 1 gives the transcript count, and for sufficiently large \(m\) the strict slack in \(32b\) absorbs the ceiling.

Use the same graph refinement on that family and the sharp mean bound
\(\mathbb E\alpha(G_q)/m\le q^2x+q(1-q)u\). For \(b\) near \(b_\infty=(s-1)/32\), the crossover is \(\lambda_*=b/95\). By (7) the two limiting upper bounds for the mean, including the vanishing record, are
\[
       H_b(q)=(1+b)q-\tfrac{96}{95}bq^2,\qquad
       H_0(q)=q+95q(1-q)\lambda_0 .
\]
The two endpoints use \(x=1-b/95,\ u=1+b\) and \(x=1+o(1)\), respectively. The intervening bound is affine in \(x\). Keeping the \(1/m\) from (7) adds at most \(q(1-q)/m\). [Sharp graph mean and concentration, Lemmas 3–4](../upper-deletion-constant/NOTES.md#2-a-sharp-graph-estimate-and-exact-host-size)

The equation \(H_{b_\infty}(q)=\kappa\) is the polynomial in Theorem 2. The displayed polynomial is strictly decreasing on \([0,1]\), and exact signs isolate \(q_*\) in \((0.96409665161,0.96409665162)\). Throughout this interval \(H_0(q)<\kappa\). For each \(q<q_*\) sufficiently near \(q_*\), first choose \(b>b_\infty\) close enough to keep \(H_b(q)<\kappa\). Then choose a positive fixed deviation below both remaining gaps and below \(2(1+b)(1-q)\). Lemma 4 gives an exponential tail with a fixed positive rate. The log count of pairs and \(\log(M+1)\) are \(o(m)\), so the exact-size argument works for all sufficiently large \(N\). Letting \(q\uparrow q_*\) proves the limsup assertion. Squaring with the rational root brackets puts the coefficient strictly between \(0.98662343\) and \(0.98662345\).

## Reproduction and sources

From the repository root run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-smaller-k3/check.py
~~~

The checker uses Python 3.10 or later, NumPy and SciPy. The tables, integer checks, and inherited threshold routines are all in the repository. The earlier literature available offline includes Phal and Gemini's fingerprint and random-host construction. Bailleul and Riblet proved the lower coefficient \(1/(3\sqrt3)\). The October sidon-palomar report and Park's independent proof give \(2/(3\sqrt3)\). A broader literature and priority check was unavailable offline. [Phal and Gemini, §§3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
