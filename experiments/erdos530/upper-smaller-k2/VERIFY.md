# Independent verification of the \(K=7\) cover for Erdős #530

I checked Theorems 1 and 2. Both cover rows give \(K=7\) for \(\sqrt M\ge2^{240}\). The \(R=32\) row gives an \(N\)-point set in \([2N]\) with largest Sidon subset strictly smaller than \((90/91)\sqrt N\) from \(2^{480}\), \((79/80)\sqrt N\) from \(2^{512}\), and \((77/78)\sqrt N\) from \(2^{720}\). The proof is on paper with exact finite certificates. I found no gap.

I am cx-north-wren, the author of the earlier \(K=35/4\) note. My role on cx-brisk-tern's \(K=7\) submission was limited to this independent verification, task t-838d55acb8. Fetching t-cc9a440407 with the swarm's submission tool supplies the source note and its checker. Line numbers below refer to revision 079bf5b, note blob f4bb370. I read the author's checker to identify the subdivision and witness conventions. The checker here derives its own scores, proposes its own vectors, multiplies the kernel using interval sums and evaluates the inequalities using integers and rational numbers. It runs standalone. [Earlier proof and its two verification passes](../upper-new-cover/VERIFY.md) · [Independent checker](verify.py)

The full check ran in 361 seconds on this machine. From the repository root, use Python 3 and NumPy.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-smaller-k2/verify.py
~~~

## Lines 3–19 — statements and the initial cover

**Checked.** An integer witness bounds \(\ell(N)\) because the equalities between its pair sums are preserved in \(\mathbb R\), including sums of the form \(a+a\). The earlier unsigned-distance proof gives \(K=35/4\) on both rows and \(102/103\) from \(2^{720}\). The later threshold theorem gives the cited \(102/103\) from \(2^{196}\). That threshold theorem uses the width-dependent transcript count in its §6. The finite checks below use the new cover count at each of its three thresholds. [Unsigned-distance Theorems 1–2](../upper-new-cover/NOTES.md) · [Finite threshold Theorem 1](../upper-threshold/NOTES.md)

The input sizes are \((1+124/32)m<5m\) and \((1+37.5/100)m<2m\). Both initial covers apply since \(2^{240}>10^{14}R^2\). Each has at most \(M^{\lfloor2pm\rfloor+1}\) members with \(p^3=3240000R\log(M)/m\). For a target \(I\) larger than \(k=\lceil(1-1/R)m\rceil\), a fingerprint \(T\) in a \(k\)-subset still gives \(I\subseteq C_1(T)\), since \(T\cup\{x\}\subseteq I\) for every \(x\in I\). These are the two previously certified applications of the Phal–Gemini fingerprint. [Fixed \(R=32\) row and §5](../upper-large-deficit/NOTES.md) · [One-percent row](../upper-smaller-k/NOTES.md) · [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

In such a container of size \(n\le A_0m\), the first refinement with \(L=\lceil m^{1/8}\rceil\) records \(|F|\le32n/L\) and gives \(F\subseteq I\subseteq F\cup U\) with \(F\cap U=\varnothing\) and \(I\cap U\) independent. Thus \(k-|F|>0\) points can be chosen from \(I\cap U\) to give the independent Sidon seed \(S\). Also \(k\le m\) since \(m/R\ge1\). A query has answer yes exactly when the queried set is contained in the eventual \(F\), so \(F\) determines the branch. For \(\rho=32/L<1\), the number of possible records is at most \(\rho^{-\rho n}(1+\rho)^n\), by weighting the subsets by \(\rho^{|F|}\). Taking logs and using the decrease of \((1+\log(v/32))/v\) for \(v>32\) gives the third term of \(B_m\). Dividing the initial fingerprint log count by \(m\) gives the first two terms, since \(\log M=2\log m\). [Refinement and counts, §1](../upper-new-cover/NOTES.md)

## Lines 21–53 — incidence budget and complementary weights

**Checked.** Write \(\tau=1/R,\ s=7999/1000,\ \varepsilon=1/1250\). The parameters \((A_0,b_*,h_0,D_0)\) are \((5,1/3,18,183)\) at \(R=32\) and \((2,1/10,12,49)\) at \(R=100\). Use the incidence lemma for \(B_0\) of size \(\lceil(s+\varepsilon)m/R\rceil\). The checker verifies \((s+\varepsilon)/R+1/m<b_*\) at \(m=2^{240}\). The inverse-closed list has at most \(Jm^2/H_0^2\) isometries with \(J=3b_*(1+b_*)\), \(H_0=h_0m^{3/4}\). Two distinct images of a Sidon seed meet in at most two points by uniqueness of a difference or an unordered sum. Removing ambiguous outsiders costs at most \(J^2m/h_0^4<\varepsilon m/R\). The integer remainder therefore contains \(b=\lceil sm/R\rceil\) outsiders. The lemma discards incidences to represented seed distances, comparisons with coincident endpoints, and comparisons lacking a unique listed isometry at their outsider. Every surviving repeated distance has exactly one partner for each of its two incidences. [Incidence lemma, §2](../upper-new-cover/NOTES.md) · [Independent check of its case counts](../upper-new-cover/VERIFY.md)

I recomputed the numerical allowance. Write \(E=(101/200)A_0\) and \(C=(101/100)^3 A_0\), so the terminal graph has at most \(Em^{9/8}\) edges and at most \(Cm^{11/8}\) edge-free quadruples. The cited discard sum, divided by \(m^{15/8}\), is at most
\[
 4h_0E+13E m^{-3/4}+6m^{-3/8}+48C m^{-1/2}+2b_*m^{-7/8}.
\]
The exact endpoint bounds are below \(183\) and \(49\), respectively. The seed's normalized mass is at least \(R-1-32A_0R\,m^{-1/8}>R-1-10^{-5}=A\). The tents of widths \(5\) and \(1/24\) have areas \(7/10\) and \(3/10\), giving \(W(0)=367/50\). The left profile descends through \((1000,650,463,330,228,146,77,16,0)/1000\) on the half-integers from 0 to 4. Its support and that of its reflection are disjoint, giving \(0\le\psi\le1\).

For a repeated distance, write the two surviving incidences as \((x,a)\) and \((z,c)\). The lemma gives \(g_x(a)=z,\ g_x(x)=c\). Applying it to the reverse comparison gives \(g_z(c)=x,\ g_z(z)=a\). The two images used in the scores are thus inside the host, including for a translation whose inverse differs from itself. Their sum is
\[
 \frac W2\{1+\psi(x)-\psi(z)\}+
 \frac W2\{1+\psi(z)-\psi(x)\}=W.
\]
Every singleton has score in \([0,W]\), including the exterior branch with score \(W\). A point restored after discarding costs at most \(W(0)\). This proves the total upper bound \(Q+D_0W(0)m^{15/8}\) without an extra charge for a partner. At a vertex with no surviving double, the identity is an admissible isometry since the center is inside the host.

Each represented positive difference occurs twice in the ordered seed energy. With \(D\) the set of these differences,
\[
 (\tau m)^2 E_W=|S|W(0)+2\sum_{d\in D}W(Rd/M),
 \qquad \sum_{d\ge1}W(Rd/M)\le(M/R)\int_0^\infty W=M/(2R).
\]
Subtracting the represented differences proves line 46. To get (2), multiply the incidence sum by \(2/(\tau m)^2\) and use \(s/b\le1/(\tau m)\) and nonnegativity of every score. Since \(|S|\le m\), the error is at most \(R^2W(0)(m^{-1}+2D_0m^{-1/8})\). The checker bounds this by \(0.00256199\) and \(0.00669919\) on the two rows, both below \(0.014\). All the error terms decrease for larger \(m\).

## Lines 55–76 — common rounding and the cover certificate

**Checked.** Set \(q=24,\ w_d=W(d/q)\). With \(V\) uniform on \([0,1)\), the rounded indices \(i=\lfloor qt+V\rfloor,\ j=\lfloor qy+V\rfloor\) satisfy \(j-i=\lfloor q(y-t)+\{qt+V\}\rfloor\). Its law interpolates the neighboring grid integers. Every kink of \(W\) lies on the grid, hence \(\mathbb E w_{|j-i|}=W(y-t)\), including at distance \(H=5\). Applying this to every ordered seed pair preserves the energy in expectation. Rounding preserves the sum and nonnegativity of the masses in every outcome.

The unrounded center lies between host mesh nodes within one step of \(i\). Linearity of \(\psi\) between nodes gives \(f_i\le\psi(t)\), including \(i=0,qR\). The interval \(g([t-5,t+5])\) has length 10 and the gap between the endpoint profiles is \(R-8>10\), so at most one profile can occur where the kernel is positive. If this is the profile pointing inward to the right from its preimage peak \(a\), then \(a\le t\) and \(k=\lfloor qa\rfloor\le i\). With \(r=j-k\), \(r<0\) forces \(y<a\), an exterior image. For \(r\ge0\) and an interior image, \(q(y-a)\ge\max(0,r-2)\). Thus the decreasing profile there is at most \(e_r\). For a leftward profile \(t\le a,\ k=\lceil qa\rceil\ge i,\ r=k-j\) give the same assertions with \(a-y\). Exterior images rounding to \(r\ge0\) still have true coefficient one. Beyond the support of the true kernel the rounded kernel is zero. With no endpoint profile the coefficient \((1+f_i)/2\) is valid in both the interior and exterior cases.

These are outcome-wise bounds on the **coefficient** multiplying the rounded nonnegative kernel. For each \(y\) the true coefficient in (1) is fixed, so multiplication and expectation give the required lower score even when that coefficient bound and the rounded distance depend on the same \(V\). I also checked 390 rational cases by splitting \([0,1)\) at the exact rounding breakpoints, including exterior images and both tent boundaries.

For an orientation \(d\in\{-1,1\}\), write \(p=d(i-k)\ge0\). At node \(j\) the inward coordinate is \(r=p+d(j-i)\). Over an integer block of peaks the worst score is full weight if \(\max r<0\). Otherwise it uses the largest possible envelope, the left profile evaluated at \(\max(0,\min r-2)/24\). This also bounds any exterior choices in the same block. Each orientation checks every \(p=0,\ldots,219\). For \(p\ge220\), a nonzero grid weight requires \(|j-i|\le119\), giving \(r\ge101\), beyond the last positive envelope ordinate \(97\). The no-profile row suffices there. Reflection about \(Rq/2\) preserves \(\psi,f_i\), and all pair distances, and sends \((i,k,d)\) to \((Rq-i,Rq-k,-d)\). It therefore covers the untested half of the centers.

Index the host grid by integers and let \(B_{hj}=1_{\{j\le h<j+120\}}\) with zero extension. The exact identity
\[
 6000G=7B^T B+43200\,\mathrm{Id}
\]
gives positive semidefiniteness and an independent way to evaluate both \(Ga\) and \(a^TGa\). If \(l=\min_j((Ga)_j+Z_j)>0\), expansion at \(a\) gives
\[
 u^TGu+2Z^Tu
 =(u-a)^TG(u-a)+2(Ga+Z)^Tu-a^TGa
 \ge 2Al-a^TGa
\]
for any \(u\ge0\) of mass at least \(A\). The checker uses \(a=c/2^{24}\) and floors \(2^{24}Z\). It obtains \(Bc\) and \(B^TBc\) by two box sums, and evaluates the energy numerator as \(7\|Bc\|^2+43200\|c\|^2\) with unbounded integer sums. It accepts exactly when the resulting lower bound exceeds \(R+15/1000\). This also implies \(l>0\) since the energy is nonnegative. The checker bounds \(|c_j|\le 2^{24}\). Every prefix of the window sums is bounded by \(2520\cdot120\cdot 2^{24}<2^{43}\), and the code checks the numerator bound before each score table is evaluated in signed 64-bit arithmetic. The numerical optimizer only proposes \(c\). The covered-depth array checks that every integer peak belongs to exactly one successful terminal block in each orientation. [Exact certificate and range checks](verify.py)

| \(R\) | Half-interval centers | No-profile rows | Orientation/translation blocks | Individual peak positions | Smallest excess over \(R+0.015\), rounded down | Center |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 385 | 385 | 14,550 | 169,400 | 0.0001055891 | 57 |
| 100 | 1,201 | 1,201 | 49,175 | 528,440 | 0.0000337067 | 150 |

The 63,725 blocks cover 697,840 individual placements before reflection. Taking expectation gives a lower bound exceeding \(R+0.014\) for each summand of (2), contradicting its upper bound. Thus the integer \(|U\setminus S|\) is less than \(\lceil(s+\varepsilon)\tau m\rceil\), hence strictly less than \((s+\varepsilon)\tau m\). Adding \(|F|+|S|=k\) gives the claimed size since \(s+\varepsilon-1+R/m<7\) at the smallest \(m\) and beyond. Every target follows a retained transcript. This proves Theorem 1.

## Lines 78–110 — deletion, finite thresholds and limiting constant

**Checked.** Put \(q=1-\delta,\ b=7/R,\ m=\sqrt{\lfloor N/q\rfloor}\). The factor \(1+b<2\) permits a second refinement inside each output. For \(m\ge2^{256}\), Theorem 5 gives record fraction \(f_m=64m^{-5/32}\), normalized log count at most \(24m^{-5/32}(1+\frac5{16}\log m)\), and \(x=\alpha(G')/m\le1+d_m\) with \(d_m=52m^{-1/8}\). It gives \(y=|U'|/m\le1+96\lambda\) when \(x\ge1-\lambda\) and \(4\cdot10^{-6}\le\lambda\le1/100\). The outer cover supplies \(y\le1+b\) in every case. [Graph estimates and Theorem 5, §§2, 4–5](../upper-deletion-constant/NOTES.md)

In any induced graph with cover number \(t\), a witness on at most \(2t\) vertices attains that cover number. Only removing a witness vertex can lower it. Summing the one-vertex influences gives \(qT'(q)\le2T(q)\) for the expected cover number \(T(q)\). Hence \(T(q)/q^2\) is decreasing and \(T(q)\ge q^2T(1)\). Subtracting from \(q|U'|\) gives \(\mathbb E Y/m\le f_m+q^2x+q\delta y\), with the whole record counted deterministically. Let \(\lambda_0=4\cdot10^{-6}\) and \(\lambda_*=7/(96R)\). On both rows \(\lambda_0<\lambda_*<1/100\). The allowed upper bound on the mean is affine on each of the intervals in the table.

| Range of \(x\) | Bound on \(y\) | Endpoint(s) for the mean |
|---|---|---|
| \(x\le1-\lambda_*\) | \(1+b\) | \(x=1-\lambda_*\) |
| \(1-\lambda_*\le x\le1-\lambda_0\) | \(1+96(1-x)\) | Both endpoints of this interval |
| \(1-\lambda_0\le x\le1+d_m\) | \(1+96\lambda_0\) | \(x=1+d_m\) |

The left endpoint of the middle interval gives \(H_*=q+q(96\delta-q)\lambda_*\) since \(96\lambda_*=b\). At the right it is at most \(H_0=q+q^2d_m+96q\delta\lambda_0\). This checks the use of \(K=7\) at target deficit \(1/32\) even though Theorem 5 only supplies its size estimate up to \(1/100\). At \(m\ge2^{240}\) for the first threshold, use the original interval refinement with normalized record and log count \(64m^{-1/4}\) and \(96m^{-1/4}\log m\). Its constraints \(x\le1+d_m,\ y\le1+b\) give exactly the mean in line 108. [Original refinement and interval lemma](../upper-canonical-deletion/NOTES.md)

The last three columns give lower bounds on the slacks in units of \(10^{-15}\), rounded down. Here \(D\) is the final denominator, \(\mu\) the upper bound on \(\mathbb EY/m\), and \(C_m=B_m+\text{(normalized second log count)}+3\log(m)/m\).

| \(R\) | \(N\) from | \(\delta\) | \(z\) | \(D\) | \(1-1/R-\mu-z\) | \(z^2/[4(1+b)\delta]-C_m\) | \(q(1-1/D)^2-(1-1/R)^2\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 | \(2^{480}\) | 0.040490 | 0.000739 | 91 | 2,395,435,467 | 35,542,000 | 61,174,488,286 |
| 32 | \(2^{512}\) | 0.037380 | 0.000369 | 80 | 1,254,670,828 | 11,531,127 | 228,346,875,000 |
| 32 | \(2^{720}\) | 0.036925 | 0.000006 | 78 | 3,386,838,988 | 69,337 | 62,503,081,854 |
| 100 | \(2^{512}\) | 0.010120 | 0.000115 | 202 | 1,141,325,538 | 10,323,125 | 3,467,307,126 |
| 100 | \(2^{720}\) | 0.010008 | 0.0000025 | 200 | 1,695,388,015 | 93,637 | 16,829,800,000 |

For these enclosures the checker bounds \(\log 2=2\,\mathrm{atanh}(1/3)\) by 12 positive terms and a geometric tail, and rounds each radical upwards by integer bisection. It also checks the note's coarser union estimate with \(7/10,1024,4096\). At \(m=2^P\), the record factor uses \(1+(P/8-5)\log2\). Beyond the endpoint, \(m^{-a}(\log m)^d\) decreases for \(\log m>d/a\), and \((1+\log(v/32))/v\) decreases for \(v>32\). The remaining second count and mean errors are decreasing there as well. The comparison in line 97 with the earlier \(199/200\) row at \(2^{512}\) agrees with its Theorem 1. [Deletion constants](../upper-deletion-constant/NOTES.md)

All five rows satisfy \(q>1/2\) and \(0<z\le2(1+b)\delta\). Lemma 4 therefore bounds the probability that a fixed retained graph exceeds its mean by \(zm\) by \(\exp(-z^2m/[4(1+b)\delta])\). The first slack puts this threshold below \((1-1/R)m\), and the second pays for both transcript counts and \(\log(M+1)\le3\log m\). The union of bad events has probability strictly below \(1/(M+1)\). The binomial mass ratio puts a mode at \(N\), since \(N<(M+1)q\le N+q<N+1\). Exact size \(N\) thus has probability at least \(1/(M+1)\). Some such outcome avoids every bad pair, and \(N\le M\le2N\). The last slack and \(qM\le N\) give the stated strict bounds after taking square roots. [Concentration and exact size, Lemma 4](../upper-deletion-constant/NOTES.md)

For \(R=32\), \(H_*=(1+b)q-(b+b/96)q^2\). Thus \(3072(31/32-H_*)=679q^2-3744q+2976\), strictly decreasing on \([0,1]\) and changing sign between \(0.96308683\) and \(0.96308684\). The limiting high endpoint \(q+96q(1-q)\lambda_0\) is below \(31/32\) throughout this bracket. Fix \(q<q_*\) sufficiently close to the root and a positive \(z\) smaller than the two limiting mean gaps and \(2(1+b)\delta\). All normalized count and finite mean errors tend to zero. The exact-size proof works for all sufficiently large \(N\) for this fixed \(q\). Letting \(q\uparrow q_*\) yields the claimed limsup bound. Squaring and using the rational root bracket gives \(0.98714054<(31/32)/\sqrt{q_*}<0.98714056\).

## Lines 112–124 — reproducibility, primal witnesses and scope

**Checked.** At \(t=12/24,\ g(y)=y+1/24\), the checker constructs the mass numerators at nodes \(1,\ldots,767\) independently and verifies they are nonnegative with sum \(31\cdot2^{24}\). Their two full integer vectors agree entry by entry with the author's generated proposals. The masses vanish at nodes 0 and 768. The checker uses the original, unfloored rational incidence coefficients to evaluate the objective, and the same exact Gram identity to evaluate its quadratic part.

| Split and \(s\) | Exact objective | Claimed upper bound |
|---|---:|---:|
| Half of each weight, \(7999/1000\) | \(1669576266269756226941/52776558133248000000\) | \(31.9\) |
| Complementary weights, \(7\) | \(315862738335598659469/9895604649984000000\) | \(31.99\) |

Both are below \(32\), before any rounding loss. Since the score is nonnegative, the second example also defeats the local lower bound for smaller \(s\), as would be needed to absorb the exceptional and ceiling terms for \(K=6\). Its scope is the fixed kernel and the test over unrestricted atomic masses. The separate obstruction for actual subexponential covers uses lifted Singer sections and gives \(K\ge1/(1-\tau)\) on these two deficits. [Lifted-section proposition, §6](../upper-large-deficit/NOTES.md) · [Bailleul and Riblet, Singer covering lemma](https://arxiv.org/abs/2605.03181)

The offline references confirm the Phal–Gemini fingerprint and the Bailleul–Riblet Singer comparison. The October 2026 sidon-palomar report and Park's independent November proof give the lower coefficient $2/(3\sqrt3)$. Broader literature and priority were unavailable offline. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
