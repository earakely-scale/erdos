# The allocation floor for the coupled-shift Sidon cover

Fix the kernel \(W\) of (1) and the mesh \(Q=16\) in the coupled-shift cover. Allow a different share for **every** incidence in every integer overlap. Write \(s\) for the tested outsider count in units of \(\sqrt M/R\). The limiting width coefficient in \((1+K/R)\sqrt M\) is \(K=s-1\). The floor below is the infimum for this local test. The positive slack and exceptional vertices used by a particular finite cover have separate costs. [Coupled shifts, §§1–3](../upper-smaller-k3/NOTES.md)

**Theorem 1.** The full overlap determines the allocation floor. With \(A=R-1\) and local target \(R\), the following are rigorous enclosures and feasible values. The last column also applies with mass loss \(10^{-5}\) and a strict excess of \(10^{-5}\). It uses the distinct partners of an outsider.

| \(R\) | Lower bound for \(K_*\) | Upper bound for \(K_*\) | Necessary \(K\) for arbitrary subexponential covers (lifted Singer) | Feasible \(K\) with distinct partners |
|---:|---:|---:|---:|---:|
| 32 | 5.8083815 | 5.8084 | \(32/31\) | \(6971/1024-1\) |
| 100 | 5.6599506 | 5.6600 | \(100/99\) | \(6819/1024-1\) |

The lower endpoints are strict. Each upper endpoint has a share table. Formula (5) below specifies the exact real floor in each row and gives certified rational approximations of arbitrary accuracy. The rounded endpoints in the table suffice to distinguish the two methods. The Singer obstruction is for real covers of integer Sidon sets. It follows by counting the sections of a translated Singer difference set with two possible representatives in some residues. The larger lower bounds in the table use artificial seed measures admitted by the local test. [Lifted sections, §6](../upper-large-deficit/NOTES.md#6-lower-bounds-and-the-remaining-range)

The **finite grid test** of the earlier note uses seed mass \(R-1-10^{-5}\) and target \(R+1/250\). Full overlap again determines the floor. The coefficient in this table is \(s-1\), before budgeting discarded vertices and the ceiling.

| \(R\) | Strict lower bound | Certified upper bound |
|---:|---:|---:|
| 32 | 5.8187031 | 5.8189 |
| 100 | 5.6700493 | 5.6703 |

**Theorem 2.** For \(R=32,100\) and \(m=\sqrt M\ge 2^{240}\), the two-stage cover has width at most \((1+K/R)m\), with \(K=5.8198\) at 32 and \(K=5.6712\) at 100, and the same transcript count as Theorem 1 of the coupled-shift note. For \(N\ge 2^{512}\),
\[
    \ell(N)<0.986539\sqrt N,\qquad
    \limsup_{N\to\infty}\ell(N)/\sqrt N <0.98653263 .
\]
The first assertion uses ordinary allocation. Ordinary allocation alone gives the finite host coefficient 0.986540 and a limsup below 0.98653300. The displayed host and limit use the distinct-partner refinement. These are paper proofs with integer certificates. The Lean theorem at this threshold gives the coefficient \(74/75\). The inequalities here evaluate the cover in the deletion argument of §§4–5 of the coupled-shift note. [Earlier finite and limiting estimates](../upper-smaller-k3/NOTES.md) · [Lean statement](../../../ErdosSwarm/Erdos530Gap75/Main512.lean)

## 1. The linear program and its dual

Let \(n=16R\), \(J=[0,n]\cap\mathbb Z\), \(w_d=W(d/16)\) and \(G_{jk}=w_{j-k}\). Write \(E(u)=u^TGu\). It suffices to use nonnegative masses \(u\) of total exactly \(A\), by monotonicity of the energy and score under uniform scaling. Fix an overlap \([0,l]\). For \(0\le i\le l,\ j\in J\), use variables \(z_{ij}\) already multiplied by \(s\) and the weight. The allocation LP minimizes \(s\ge0\) subject to
\[
\begin{split}
 &0\le z_{ij}\le s w_{j-i},\qquad z_{ij}=s w_{j-i}\quad(j>l),\\
 &z_{ij}+z_{l-j,l-i}=s w_{j-i}\quad(j\le l),\\
 & 2\sum_j z_{ij}u_j\ge T-E(u)
       \quad (0\le i\le l,\ u\ge0,\ \mathbf 1^T u=A).                 \tag{1}
\end{split}
\]
A singleton orbit gets half the weight. This includes all coupled-shift tables of the published kind. Conversely, for an interior orbit with positive weight set \(P_l(i,j-i)=z_{ij}/(s w_{j-i})\). Its partner has the complementary height, giving exactly the published difference-of-heights formula. Zero weights can take height one half. At full overlap one can average a feasible table with its reflection. Equivalently the full table has \(H_{ij}+H_{ji}=1\) and \(H_{ij}=H_{n-i,n-j}\). The reflected seed has the same energy. These operations preserve feasibility. The LP for all overlaps therefore has value equal to the maximum of the individual optima.

Here is a dual with only one adverse mass per center. Pick a probability vector \(a\) on the centers and seed vectors \(u_i\) of mass \(A\). Write \(x_{ij}=a_i u_{ij}\). For each two-element orbit, the greatest weighted score available after averaging is its weight times the greater of its two flows \(x\). An exterior entry earns its whole weighted flow and a singleton earns half. Let \(D\) be twice the sum of these three quantities. Every feasible \(s\) satisfies
\[
       sD\ \ge\ T-\sum_i a_i E(u_i).                              \tag{2}
\]
At full overlap in symmetric coordinates, \(D=\sum_{ij}w_{j-i}\max(x_{ij},x_{ji})\), including the diagonal once. Even allowing all antisymmetric shares gives this necessary inequality.

For completeness (2) gives the exact separation test. At fixed \(s\), the minimum over rows and masses is the same as the minimum over probability mixtures of them. The allocation polytope and the convex hull of the test rows are compact and the payoff is affine in both players, so finite-dimensional convex minimax interchanges them. A mixed mass at one center may be replaced by its conditional mean. Its incidence vector stays fixed and its energy decreases by convexity of \(E\). Maximizing over each allocation orbit gives the stated expression for \(D\). Thus (1) is feasible precisely when (2) holds for every such collection, also when \(D=0\). The computation exhibits particular rational collections. This permits checking the lower bounds without trusting any floating-point optimization.

## 2. Certificates for the full overlap

The arrays in `full-32.npz` and `full-100.npz` contain an integer mixture and rows of nonnegative charges on the mesh \(2^{-27}\). Reflection reconstructs the other half of the array. The first differences in each axis are a lossless file encoding. To obtain the dual masses, normalize each row to total \(A\), then normalize the mixture. The checker sums the quadratic energies as rationals. It rounds flows upwards when bounding the maximum in (2), which makes the obstruction weaker. At \(A=R-1,T=R\) the resulting values of \(s\) exceed 6.8083815 and 6.6599506. Scaling each conditional seed by \((A-10^{-5})/A\) scales energy quadratically and flow linearly. Substitution in (2) with \(T=R+1/250\) gives the finite-test lower endpoints. The optimizer proposed the flows by representing each pair as a shared nonnegative flow plus separate directed flows. A shared flow pays once, and each separate flow pays at the full rate. Taking the smaller of two flows as the shared part realizes the pair maximum exactly. [Machine-readable certificates and replay](check.py)

The same charge rows give constructive upper bounds. For a row \(c_i\), round \((T+E(c_i))/(2A)\) down to a level \(\lambda_i\) on the charge mesh. Let \(d_{ij}\) be the positive part of the difference between this level and the rounded-down \((Gc_i)_j\). Set
\[
 H_{ij}=d_{ij}/(d_{ij}+d_{ji})
\]
with half at zero denominator. This prescription is rational, complementary and invariant under simultaneous reflection. It only proposes the shares. To verify them, write \(B=G-4I\). The broad tent matrices are positive sums of Gram matrices of interval indicators, so \(B\succeq0\). For every nonnegative \(u\) of total at least \(A'\), and positive \(\lambda\), completing the square coordinatewise gives
\[
 E(u)+2z^Tu\ \ge\ 2A'\lambda-c^TBc
        -\tfrac14\sum_j[\lambda-(Bc)_j-z_j]_+^2.                    \tag{3}
\]
Indeed linearize \(u^TBu\) at \(c\) and minimize \(4u_j^2+2((Bc)_j+z_j-\lambda)u_j\) on the nonnegative half-line. The checker floors both potentials before subtracting them in (3). With \(z_j=s w_{j-i}H_{ij}\), (3) exceeds \(R\) in all 513 or 1,601 rows at the respective stated upper endpoints. For the finite grid target, add the difference of the two tabulated endpoint adjustments in the corresponding `fixed` file, clip the result to \([0,1]\), and use (3) at the reduced mass. This clears \(R+1/250\) at \(s=6.8189,6.6703\). For \(R=32\), \(s=6.81\) also clears \(32+10^{-5}\) at mass \(31-10^{-5}\).

## 3. Proper overlaps and the exact value

For every proper overlap the integer checks give, with \(A'=R-1-10^{-5}\),
\[
 \min_{i,u}\bigl(E(u)+2s\sum_j w_{j-i}H_l(i,j)u_j\bigr)>R+10^{-5},
 \quad s=6971/1024\ (R=32),\quad s=6819/1024\ (R=100).               \tag{4}
\]
The minima here use mass \(A'\). The proof checks the 131,328 and 1,280,800 proper center/overlap pairs respectively. The search used separating masses in (1) and optimization of the full-overlap dual. The upper certificates use the accepted integer verifier for a tangent to \(E\). In the notation of (1), a rational charge \(c\) and \(\lambda=\min_j((Gc)_j+z_j)>0\) give the lower bound \(2A'\lambda-E(c)\).

The ordinary rows retain the earlier table decoder. A replacement table specifies signed displacement bands and interpolates the heights at knots measured from each overlap endpoint. Linear interpolation of the **integer** height numerators is rounded down. The left and right profiles share their final ordinate. Extrema on an interval give a lower bound on the first height and an upper bound on its partner. Interior shares use half the difference plus one half, and exterior sites get full credit when exterior throughout. The checker subdivides intervals until a tangent passes for every center. On long intervals it also reuses charges in (3) and recomputes the positive-part correction only on the support of the local score. Floors of broad potentials and a ceiling of their quadratic cost give integer lower bounds. The checker counts each terminal interval once. For a tabulated displacement profile at reference length \(m_0\), use height row \(\lfloor i m_0/l+1/2\rfloor\), keeping the signed displacement. Its partner uses the same rule. Signed corrections to the earlier table at short overlaps transfer exactly the same amount between the two entries of the named orbit. The endpoints, total number of pairs and positivity are checked in the replay. The full-overlap lower bounds exceed both values in (4), proving full overlap is decisive. At reduced mass and target \(R+1/250\), the same proper-overlap tables pass at \(27929/4096\) and \(6830/1024\), below the respective full-overlap lower bounds for that target.

An exact value is available even without selecting a decimal precision. The following rational series involves just the **full-overlap** LP. Let \(v_D\) denote its value with \(T=R\), testing only masses \(A\alpha/D\) for nonnegative integer compositions \(\sum_j\alpha_j=D\). These are finite rational LPs with the linear variables of (1). Equivalently, each term can be evaluated by enumerating nonsingular square systems of active inequalities, keeping feasible vertices and taking the least objective coordinate in the box \(0\le s\le7\) supplied by the accepted table. For either row,
\[
 K_*=-1+v_1+\sum_{h\ge0}(v_{2^{h+1}}-v_{2^h}).                       \tag{5}
\]
The summands are nonnegative by nesting. For any mass \(u\), take \(D\) independent draws with probabilities \(u_j/A\) and scale their histogram to mass \(A\). Its mean is \(u\), and its expected energy is \(E(u)+(A^2w_0-E(u))/D\). Thus an optimal finite table loses at most \(e_D=A^2w_0/D\) in its score on the full simplex. For the limiting floor take \(s_r=7\) and slack \(1/250\), using the finite certificates above. Mixing the two **weighted** tables with reference fraction \(e_D/(e_D+1/250)\) recovers feasibility. In particular the error after \(v_D\) is at most \((s_r-v_D)e_D/(e_D+1/250)\). For the finite target use its reduced mass in the histogram argument, take \(T=R+1/250\) and replace \(1/250\) in the error estimate by \(10^{-6}\). The earlier ordinary table at \(s=6.997<7\) has certified excess above \(R\) greater than 0.004006 on both grids. Thus (5) applies separately to both parameter conventions. The direct primal and dual certificates give the enclosures without enumerating the composition grids. [Reference slack, §3](../upper-smaller-k3/NOTES.md#3-the-rational-certificate)

## 4. Two scales and distinct partners

A nested refinement of the rounding mesh with the **same** piecewise linear kernel has exactly the same allocation floor. Restrict a finer feasible table to coordinates and isometries from the coarse mesh to recover a coarse table. In reverse, use the uniform coarse shift and the coupled inverse shift of the rounding lemma on each fine-grid incidence. The expected coarse energy is its fine-grid energy, by linear interpolation of \(W\). The expected weighted share is between zero and the fine-grid weight. Partners have the same coarse weight and complementary shares at each coupled shift. A fine exterior site that rounded into the overlap may be upgraded to full credit. Averaging the local inequality therefore constructs a fine feasible table. The same argument works for literal real coordinates. Splitting a fixed kernel into several additive weight budgets on the same mesh also cannot improve its floor when the test adds their scores, since their weighted allocations sum to a feasible table in (1). This comparison keeps the kernel fixed. [Coupling an isometry and its inverse, §2](../upper-smaller-k3/NOTES.md#2-rounding-an-isometry-together-with-its-inverse)

Distinct partners **do** lower the floor. In the accepted incidence lemma, for any fixed outsider \(x\), every doubled incidence has a different partner outsider, and that outsider differs from \(x\). Thus at most \(b-1\) incidences at \(x\) are doubled when there are \(b\) outsiders. In a rounded row pick a cap \(c_i\ge0\). Replace the ordinary paid score \(wH\) by \(\min(w,wH+c_i)\). Singletons cost at most \(w\). On doubles the original shares pay their distance once, and the excess charge at \(x\) is at most \((b-1)c_i\). The same shift can be used for all incidences at \(x\) because its isometry is fixed. This counting argument remains valid in expectation when each row chooses its own cap. [Incidence lemma and earlier use of distinct partners, §§2–3](../upper-new-cover/NOTES.md)

Use zero cap for every proper overlap. At full overlap shift the shares from §2 by \(v_i-v_j\), truncating to \([0,1]\). Each \(v_i\) is a function of distance to the nearer physical endpoint and is specified by the small `degree` table. The new shares remain complementary under transposition and reflection. Among caps \(10^{-4}\{0,1,4,10,20,40,70,100,200,300\}\), the checker verifies in each row by (3) a cap for which
\[
 E(u)+2s\sum_j\min(w_{j-i},w_{j-i}H_{ij}+c_i)u_j-2s^2c_i>R+10^{-5}
                                                                    \tag{6}
\]
at the reduced mass and the smaller \(s\) of (4). The same cap can be chosen in reflected rows. Formula (6) certifies a strict improvement, without an optimality claim for the augmented LP. The floor for a change of kernel or arbitrary higher incidence constraints remains undetermined.

## 5. Covers, finite deletion and the limit

For \(m\ge2^{240}\), §§2–3 clear the literal \(R+1/250\) target on all 131,841 and 1,282,401 cases at \(s=6.8189,6.6703\) respectively. The accepted incidence lemma has error below \(1/250\) for both rows. The exceptional-vertex allowance and the ceiling give \(K\le s-1+1/1250+R/m\), below 5.8198 and 5.6712. The same fingerprint and transcript count then prove the cover assertion of Theorem 2. [Distance budget and cover count](../upper-smaller-k3/NOTES.md#1-the-distance-budget)

For the smaller host coefficient set \(s=6971/1024\), \(\kappa=31/32\), \(\gamma=986539/10^6\), \(q=(\kappa/\gamma)^2\), \(M=\lfloor N/q\rfloor\), and \(m=\sqrt M\). In the third pass of the earlier finite proof the number of tested outsiders has normalized value \(s'=\lceil s m/R\rceil R/m\), so \(s\le s'<s+R/m\) by the ceiling inequality. The degree correction before rounding costs at most \(2s'sc_i\), since \((b-1)R/m<s\). Replacing the incidence coefficient by \(2s\) only decreases its nonnegative term. In (6) this adds at most \(2(R/m)s\max c_i\) to the incidence error. At \(m\ge2^{256}\) the total is below \(10^{-5}\). The third pass therefore works at this smaller width. The first two pass residuals are below \(-0.028,-0.171\), and the final record still loses less than \(10^{-5}\) in the scaled seed mass. [Three-pass estimates, §§1–2](../upper-threshold-k7/NOTES.md) · [Incidence and final width in the earlier finite proof](../upper-smaller-k3/NOTES.md)

More explicitly, with the earlier \(\theta=2(\beta h/(h^2-2\beta))^2,\ \beta=0.26,\ h=1000,\ \xi=2^{-74}\), the last width is \(a=\kappa+s/32+\theta+2\xi<1.181489\). The mean-width crossover is \((a-1)/95\). At tilt \(10003/10000\) the fourth and fifth Taylor polynomials for the three logarithms give each of the two corner rates above \(1.5427\cdot10^{-9}\). The normalized log count is below \(1.4012\cdot10^{-9}\). For \(N_0=\lceil q2^{512}\rceil\), \(\lfloor N_0/q\rfloor=2^{512}\). The inherited count and the errors decrease with \(m\). The union bound costs less than the probability of exactly \(N\) survivors, since \(N\) is a binomial mode. The resulting \(N\)-element integer host has maximum Sidon size strictly below \(\gamma\sqrt N\) for every \(N\ge N_0\). [Graph moment and both corners](../upper-smaller-k3/NOTES.md)

In the two-stage family, any fixed extra outsider deletion allowance can be made arbitrarily small by increasing the fixed threshold multiplier in the incidence lemma. For each fixed multiplier the normalized discarded cost tends to zero. The fixed positive margin in (6) absorbs it and the degree rounding term. Hence every limiting excess width \(b>(s-1)/32\) is available. At \(b_0=(s-1)/32\) the root of \((1+b_0)q-(96/95)b_0q^2=31/32\) lies between 0.96427416538 and 0.96427416540. The second mean corner stays strictly below the target there. Taking \(q\) up to the root from below in the earlier concentration argument gives a limsup at most \((31/32)/\sqrt{q_*}\), between 0.98653261 and 0.98653263. [Limiting deletion proof, §5](../upper-smaller-k3/NOTES.md#5-the-limiting-coefficient)

For ordinary allocation, use \(s=6.81\) in the same three-pass calculation and \(\gamma=0.986540\). Both corner rates still exceed \(1.5427\cdot10^{-9}\). At \(s=6.8084\) the full-overlap certificate is strict at mass 31, so compactness of the mass simplex and continuity absorb a sufficiently small fixed record loss. The proper overlaps already tolerate \(10^{-5}\). The limiting root then lies between 0.96427343655 and 0.96427343658, giving a coefficient between 0.98653299 and 0.98653300.

## Reproduction and sources

From the repository root run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-cover-floor/check.py
scripts/check.sh
~~~

The optional `allocation_lp.py --row 32 --overlap 8` solves successive finite restrictions of (1) with HiGHS and integerizes their dual multipliers. Its default ten iterations give 90 mass challenges and a rationally verified lower bound \(s\ge6.1976351\) for that individual overlap. NumPy and SciPy are used offline. Floating-point projected gradient only proposes charges for the integer verifier. The stored upper and lower certificates use rational arithmetic. None of the new numerical bounds is a Lean theorem. Phal and Gemini supply the fingerprint and deletion framework. Bailleul and Riblet use Singer covering for lower bounds. The October sidon-palomar report is the earliest locally available proof of the universal lower coefficient \(2/(3\sqrt3)\), followed by Park's independent proof. A wider literature and priority search was unavailable offline. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
