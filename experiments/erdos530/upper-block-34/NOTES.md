# Packing block shifts at a common column difference

For the eight-block host at \(c=3/4\), packing all signed shifts at once rules out one of the 34 published constant profiles. Its partition, \(03|145|2|6|7\), has a different feasible profile above the threshold. **All 34 partitions survive this test.** The largest relaxed mean occurs at \(04|15|2|3|6|7\). Its exact coefficient in units of \(\sqrt M\) is \(\sqrt{57975781/200000000}=0.5384040351\ldots\), above the required \(3/(4\sqrt2)=0.5303300859\ldots\). The finite inequality and the formula for this last optimum have paper proofs below. Rational certificates give the individual verdicts and the other optima to ten decimal places. [Earlier difference count, §3](../upper-fibre-dichotomy/NOTES.md) · [The 34 input profiles](../upper-fibre-dichotomy/block-profiles.csv) · [Earlier relaxation, §3](../upper-conditional/NOTES.md)

## 1. A finite window inequality

First let \(M=8L\), \(L\ge1\). Partition the block indices \(0,\ldots,7\) into types \(P\). A fibre \(f\) with type \(P_f\) and column \(x_f\in\{0,\ldots,L-1\}\) offers the sites \(x_f+bL\) for \(b\in P_f\). Take \(n\) disjoint nonempty fibres such that choosing one site from each always gives an integer Sidon set, including uniqueness of doubled summands. Different fibres may have the same column. For an integer \(u\ge1\), let \(a_P(z)\) count the fibres of type \(P\) in \([z,z+u)\).

Write \(K_{PQ}=P-Q=\{b-c:b\in P,\ c\in Q\}\). A packing is a collection of ordered type pairs whose sets \(K_{PQ}\) are pairwise disjoint. Choose nonnegative prices \(h_{PQ}\) such that every packing has total price at most one. In particular each price is at most one.

**Theorem 1 (paper proof).** Every such price matrix satisfies
\[
 \sum_{z\in\mathbb Z}\sum_{P,Q} h_{PQ}a_P(z)a_Q(z)
 \ \le\ u^2+175nu.                                                     \tag{1}
\]
Taking \(h_{PQ}=\mathbf1_{s\in P-Q}\) recovers the single-shift bound, since symmetrizing a matrix preserves its quadratic form.

**Proof.** Put \(\varphi(d)=\max(u-|d|,0)\). Two columns of signed difference \(d\) occur together in \(\varphi(d)\) windows, including the case of identical columns. The \(n\) pairs of a fibre with itself contribute at most \(nu\). For each remaining ordered pair \((f,g)\), record \(d=x_f-x_g\) and the entire set \(K_{P_fP_g}\). Its physical differences include \(sL+d\) for every \(s\) in that set. Repeated ways of making one shift within this pair count once.

Two different records \((f,g),(h,k)\) at the same \(d\) conflict if their shift sets overlap. Such a conflict gives the same nonzero physical difference in both records. It is nonzero because the sites come from disjoint fibres. If the four fibres are distinct, the four particular choices extend to one transversal. Their repeated difference contradicts the Sidon property. Thus each conflict shares a fibre.

Fix one reference transversal and denote its site in \(f\) by \(r_f\). Equality of the two signed column differences implies
\[
 r_f-r_g-r_h+r_k=cL,\qquad -14\le c\le14,
\]
by subtracting the two reference block differences. Count the following ordered comparisons at a fixed \(c\), over **all** column differences together.

| Shared index | Reference identity | Bound |
|---|---|---:|
| \(f=h\) | \(r_k-r_g=cL\), with \(k\ne g\) | At most one ordered partner pair by Sidon, and \(n\) choices of \(f\). |
| \(g=k\) | \(r_f-r_h=cL\), with \(f\ne h\) | At most \(n\) by the same difference bound. |
| \(f=k\) | \(r_g+r_h=2r_f-cL\) | At most two ordered partners for each \(f\), hence \(2n\). |
| \(g=h\) | \(r_f+r_k=2r_g+cL\) | At most \(2n\) by uniqueness of the unordered sum. |

Reversed ordered pairs are covered by the last two rows. Overcounting comparisons with two shared indices only enlarges the bound. There are at most \(29\cdot6n=174n\) conflicts. At each \(d\), delete one endpoint of every conflict still present. A deleted record costs at most \(u\) in the window sum. The surviving records at \(d\) are a packing, so their price is at most one and their contribution is at most \(\varphi(d)\). Summing \(\sum_d\varphi(d)=u^2\) and adding the deletions and the diagonal proves (1). The charge counts conflicting pairs of records once even if they share several shifts. [Single-shift coincidence argument](../upper-fibre-dichotomy/NOTES.md#3-a-test-for-transversals-with-different-block-shifts) · [Earlier fibre-pair lemma](../upper-fibre-pairs/NOTES.md)

## 2. The constant-profile condition

In the constant-profile relaxation, \(\alpha_P\ge0\) denotes the count of type \(P\) divided by \(\sqrt L\). Substituting \(a_P(z)=u\alpha_P/\sqrt L\) in the bulk gives \(u^{-2}\sum_z a_P(z)a_Q(z)\to\alpha_P\alpha_Q\). There are \(L+O(u)\) windows and a transversal has \(\binom n2\le M-1\) by distinct positive differences. Taking \(\sqrt M\ll u\ll L\) makes the error in (1) vanish after division by \(u^2\). The normalized hit mean is \(w^{\mathsf T}\alpha/\sqrt8\), where \(w_P=1-\prod_{b\in P}d_b\) and \(100d=(55,62,30,53,62,64,28,46)\). Thus the threshold in units of \(\sqrt L\) is \(w^{\mathsf T}\alpha=3/2\).

**Proposition 2 (paper proof).** List the distinct shift sets as \(K\). Define
\[
 b_K(v)=\sum_{P,Q:\,P-Q=K}v_Pv_Q,\qquad
 H_0(v)=\max_{s=-7}^{7}\sum_{K\ni s} b_K(v).
\]
Let \(\mathcal C\) be the convex hull of the incidence vectors of all collections of disjoint \(K\), including the empty collection. The full family of limiting inequalities (1) is equivalent to \(b(\alpha)\in\mathcal C\). In particular, a direction \(v\) normalized by the old single-shift budget \(H_0(v)>0\) passes the new test exactly when \(b(v)/H_0(v)\in\mathcal C\).

**Proof.** For separate ordered type pairs the assertion is the separating-hyperplane description of their packing hull. Deleting entries from a packing is allowed, so this hull is downward closed in the nonnegative orthant. A separating functional for a nonnegative point can have its negative coefficients set to zero. This leaves its maximum on the hull unchanged and can only increase its value at the point. Normalize by the maximum on all packings to get precisely the prices in (1). Every singleton is allowed, so a nonzero nonnegative separator has positive maximum.

Grouping identical shift sets gives the stated smaller hull. Conversely, whenever a packing uses \(K\), assign it the type pair \((P,Q)\) with probability \(\alpha_P\alpha_Q/b_K(\alpha)\) over pairs giving \(K\). This realizes the prescribed typed marginals. Sets of zero demand can be dropped. The same independent deletion turns a cover with excess marginals into one with exact marginals. All these operations preserve rationality for rational input marginals. ∎

## 3. The published profiles and the exception

**Finite result (exact certificates).** For 33 of the 34 published directions \(v\), the data express \(b(v)\) as a sum of disjoint packings of total mass exactly \(H_0(v)\). Dividing the masses by \(H_0(v)\) gives a rational convex combination. Since all sets containing a single shift compete for one slot, \(H_0(v)\) is also a lower bound on the required mass. [Packing certificates](certificates.csv) · [Exact verifier](check.py)

For \(03|145|2|6|7\) call the types \(A,B,C,D,E\) in that order. The published vector is \((5,3,5,5,4)\), with \(H_0=100\). The seven shift sets below intersect pairwise, so a packing uses at most one of them.

| Type pair | Signed shifts | Demand |
|---|---|---:|
| \(AB\) | \(-5,-4,-2,-1,2\) | 15 |
| \(AC\) | \(-2,1\) | 25 |
| \(BA\) | \(-2,1,2,4,5\) | 15 |
| \(BB\) | \(-4,-3,-1,0,1,3,4\) | 9 |
| \(BD\) | \(-5,-2,-1\) | 15 |
| \(BE\) | \(-6,-3,-2\) | 12 |
| \(CB\) | \(-3,-2,1\) | 15 |

Their indicator is a separating functional with demand \(106>100\). There is a matching rational packing of mass 106 in the data. The replacement \(v=(11,7,12,13,10)\) has a packing of mass \(H_0=583\) and \(w^{\mathsf T}v=9057847/250000\). Its squared mean in units of \(M\) is
\[
 \frac{82044592275409}{291500000000000}>\frac9{32}.
\]
It passes the earlier unordered-sum budgets as well, with largest normalized sum load \(362/583\). This gives an explicit above-threshold profile for the one partition whose original direction fails.

## 4. Certifying the global optima

For each partition we optimize over all nonnegative constant profiles in Proposition 2. Let \(\Omega\) be the maximum of \(w^{\mathsf T}\alpha\). The following bounds certify the printed values on both sides.

* **Lower certificate.** For an integer direction \(v>0\), let \(T\) be the total packing mass and \(c_K\) its cover at \(K\). Take \(H=\max_K T b_K(v)/c_K\). Then \(b(v)/H\) is covered by the normalized packings, and thinning gives membership in \(\mathcal C\). Consequently \(\Omega^2\ge (w^{\mathsf T}v)^2/H\). Each of these witnesses also passes all 15 earlier unordered-sum budgets.
* **Upper certificate.** Give the shift sets nonnegative integer prices \(p_K\), with unlisted prices zero. Let \(U\) be their maximum total over disjoint packings. The symmetric matrix \(Q_{PQ}=(p_{P-Q}+p_{Q-P})/(2U)\) satisfies \(\alpha^{\mathsf T}Q\alpha\le1\) for every feasible profile. The verifier checks \(Q\) positive definite by exact Schur complements, solves \(Qz=w\), and checks the solution. Cauchy–Schwarz in the \(Q\)-inner product gives \(\Omega^2\le w^{\mathsf T}z\). To compute \(U\), process the least available shift. A packing either omits it or uses exactly one of the shift sets containing it and contained in the remaining universe. Maximizing over these cases gives a finite recursion on subsets of the 15 shifts.

**Finite result (exact certificates).** The squared bounds lie strictly between \((x-5\cdot10^{-11})^2\) and \((x+5\cdot10^{-11})^2\) for each displayed decimal \(x\). Thus the ten decimal places in the table are certified roundings of the global maxima. The smallest is \(1.5000827537\) at \(07|13|2|45|6\). The replacement partition has optimum \(1.5014686107\). The complete table gives the optimum and a lower-witness direction for each of the 34 partitions. [All 34 optima](optima.csv) · [Certificates for both bounds](certificates.csv)

**Proposition 3 (paper proof, worst partition).** For \(04|15|2|3|6|7\),
\[
 \Omega^2=\frac{57975781}{25000000}.
\]
Indeed every type is a singleton or two consecutive integers in a residue class modulo four, in the order with step four. Thus each \(P-Q\) is an interval in one of these four orders. For intervals, every nonnegative demand vector with all single-shift loads at most one lies in the packing hull. To see this for rational demands, clear a denominator \(D\) and take the resulting integer multiplicity of each interval. Within one residue class process intervals in increasing order of left endpoint. Give each interval a color free at its left endpoint. Earlier intervals meeting it all contain that endpoint, and the total load there is at most \(D\). This colors the copies with \(D\) colors. Reuse the colors across the four disjoint residue classes. Each color gives one packing. Real demands follow by approximation from below and closedness.

At shift zero the load is \(\sum_P\alpha_P^2\), so \(\Omega\le\|w\|_2\). In type order \(v=5000w=(3295,3016,3500,2350,3600,2700)\). Its loads at \(s=0,\ldots,7\) are
\[
 57975781,\quad57039570,\quad57245400,\quad45593470,\quad
 38898281,\quad30245320,\quad20005200,\quad8896500 .
\]
The negative shifts have the same loads by reversing the ordered pairs. The largest is \(\|v\|_2^2\). The interval coloring therefore makes \(\alpha=v/\|v\|_2\) feasible, attaining the upper bound. Division by eight gives the squared mean coefficient quoted above. ∎

## 5. Rounded blocks and the remaining question

For \(M=8L+r\), \(0\le r<8\), the earlier convention uses block starts \(t_b=bL+\lceil br/8\rceil\) and the columns present in each block. The proof of (1) works with the physical shift sets \(\{t_b-t_c:b\in P,\ c\in Q\}\). With \(\Delta=\{t_b-t_c:0\le b,c<8\}\), the right side becomes \(u^2+(1+6|\Delta-\Delta|)nu\), since the reference identity has right side in \(\Delta-\Delta\). Here \(|\Delta-\Delta|\le29^2\) by writing its elements \(cL+j\) with \(|c|,|j|\le14\). A clipped terminal column carries at most eight fibres and has no effect on the limiting mean. [Rounded-block convention, §3](../upper-fibre-dichotomy/NOTES.md#3-a-test-for-transversals-with-different-block-shifts)

For \(L>14\), disjoint aligned shift sets stay disjoint after rounding, since each individual shift changes from \(sL\) by at most seven. A packing with typed marginals therefore transfers to the rounded model. All 34 above-threshold witnesses survive. For the exceptional *published* direction, \(r=0\) and \(r=7\) have identical conflict patterns because all starts are multiples of \(L\) or \(L+1\), respectively. For each \(1\le r\le6\), a rational packing of mass 100 for the exact rounded shifts is included in the data. The verifier uses \(L=16\), which suffices since equality of two shifts \(sL+j\), \(|j|\le7\), is independent of \(L>14\). The ten-decimal table concerns the aligned hull. The worst partition also has the same exact maximum in the rounded model, by its feasible aligned maximizer and its shift-zero upper bound.

**What remains open.** A distribution of admissible packings at one signed column difference supplies marginal counts. Constructing column sets requires these counts at different differences to arise from the same fibres. The parent task still needs either a construction with mean \((\beta+\eta)\sqrt M\) for infinitely many \(M\) and fixed \(\eta>0\), or an inequality excluding that mean for the worst partition. The present test leaves both possibilities open. The geometric window argument follows the cited swarm notes and the sliding-window method of Phal and Gemini. The literature comparison was limited to the offline sources. [Structured-host reduction](../upper-fibre-pairs/NOTES.md) · [Phal and Gemini, paper](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

For the three-type calibration \((04)|2|6\), a balanced exact shift-2 tiling with pairwise disjoint Sidon difference sets is impossible in \(\mathbb Z_{3k^2}\) for **every \(k\ge2\)**. The paper proof covers the 2,526 sizes left by the earlier spectral count, including \(k=4\) in \(\mathbb Z_{48}\). Whether admissible systems can cover \(3k^2-o(k^2)\) residues as \(k\to\infty\) remains open, as do the integer three-type constant and the 34 partitions. [Three-type calibration](three-type/NOTES.md) · [Balanced exact tiling theorem](three-type/EXACT_CYCLIC.md)

## Reproduction

From the repository root run

~~~sh
python3 -IB experiments/erdos530/upper-block-34/check.py
scripts/check.sh
~~~

In the certificate table, letters name types in the printed partition order. A pair such as \(AB\) denotes the entire shift set \(A-B\). Equal shift sets may share a representative. Each `published`, `replacement`, `rounded-*` or `lower` row is one disjoint packing with the stated mass. An `upper` row assigns its price to every listed shift set. The checker imports the accepted profiles and matrix routines and performs all comparisons with exact integers or fractions. It classifies all 4,425 four-fibre families on three columns for the exceptional and worst partitions, then checks each conflict and the window counts in the 1,839 transversal-Sidon families. It finds 1,650 shared-fibre conflicts. Verification uses only the stored certificates and the Python standard library.
