# The terminal slope for Erdős #530

**Upper bound.** Let \(\ell(N)\) be the minimum, over all \(N\)-point sets of reals, of the size of their largest Sidon subset. The four-fifths split in §2.1 gives
\[
 s=\frac{2880000}{391819}<7.35034,\qquad
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}\le\sqrt{\frac{2488181}{2880000}}<0.92949005 .
\]
The earlier \(5/6\) split gives a limiting coefficient below \(0.92962456\) and the ten finite rows in §2, down to \(c=0.92964\).

1. §1 states the terminal slope problem exactly: the admissible slopes are an up-ray whose infimum \(s^*\) is the supremum of one ratio over terminal limits.
2. §2 certifies the slope3 kernel at gain \(2716/10000\) for \(n\ge288\). Section 2.1 certifies gain \(2721/10000\) for \(n\ge300\) and uses the counting lemma for \(4/5\le b\le1\).
3. §3 shows that the two density inequalities (P1)–(P2) alone cannot prove any slope at or below \(8.4745\). This is a barrier only for arguments whose sole inputs are those two inequalities. It is not a barrier for the slope3 proof with the transfer set to zero, whose counting Lemma 2 (upper-slope2) already excludes the configurations used.
4. §4 shows that every terminal pair built by lifting a Sidon set modulo \(v\) with boundedly many representatives per residue (the family behind the known floor) has \(\min(1,t)\le\frac{53}{20}(1-x)\) in the limit (so \(\min(1,t)/(1-x)\le2.65\) when \(x<1\), and \(t=0\) when \(x=1\)). Uniform lifts give exactly \((3+\sqrt5)/2\). So a floor above \(2.65\) needs constructions that are not such lifts.

Claims are labelled: *paper proof*, *exact check* (Python integers or Fractions), or *exploration* (floats). Nothing here is Lean-checked.

## 1. The terminal slope problem

Notation follows [upper-slope §4](../upper-slope/NOTES.md) and [upper-slope3](../upper-slope3/NOTES.md). Run the five-rule refinement on containers \(C\subseteq[1,M]\), \(M=m^2\), of size \(O(m)\), at level \(L\asymp m^{1/8}\) (or \(m^{1/16}\)). Let \(\mathcal T\) be the set of all subsequential limits
\[
 (x,t)=\lim\Big(\frac{\alpha(G)}m,\ \frac{|U|-\alpha(G)}m\Big)
\]
over terminal pairs \((F,G)\) on \(U\), for all containers and Sidon targets. Theorem 1 of slope3 needs one input from \(\mathcal T\): a slope \(s\) with
\[
 x+t/s\le1\quad\text{for every }(x,t)\in\mathcal T\text{ with }x\ge1-1/s, \tag{TS}
\]
which gives \(\limsup\ell(N)/\sqrt N\le\sqrt{1-1/s}\).

**Lemma 1.1 (paper proof).** Let \(s>0\). (TS) holds for \(s\) if and only if every \((x,t)\in\mathcal T\) satisfies
\[
 s\ge\frac t{1-x}\ \text{ if }x<1,\ t\le1;\qquad s>\frac1{1-x}\ \text{ if }x<1,\ t>1;\qquad t=0\ \text{ if }x=1 .
\]
(Terminal limits have \(x\le1\) by Theorem 5 of upper-slope2.) Since (TS) holds at some \(s\) (Theorem 5″), \(\mathcal T\) has no point with \(x=1\) and \(t>0\). Hence the admissible slopes form an up-ray with infimum
\[
 s^*=\sup_{(x,t)\in\mathcal T,\ x<1}\frac{\min(1,t)}{1-x},\qquad
 \frac{3+\sqrt5}2\le s^*\le\frac{2880000}{391819}<7.35034 .
\]
Every \(s>s^*\) is admissible. The endpoint \(s^*\) itself is admissible if and only if no \((x,t)\in\mathcal T\) with \(t>1\) has \(1/(1-x)=s^*\).

*Proof.* Let \(x<1\). The side condition \(x\ge1-1/s\) is \(s\le1/(1-x)\), and \(x+t/s>1\) is \(s<t/(1-x)\). So \((x,t)\) violates (TS) at \(s\) iff both hold. If \(t\le1\), the second implies the first, so the violated slopes are exactly \(s<t/(1-x)\). If \(t>1\), the first implies the second, so they are exactly \(s\le1/(1-x)\). If \(x=1\), the side condition holds for every \(s\), and \(1+t/s\le1\) iff \(t=0\). This proves the three conditions. In each case with \(x<1\), every violated slope is at most \(\min(1,t)/(1-x)\) and every smaller slope is violated, which gives the up-ray, its infimum \(s^*\) and the endpoint criterion. The upper bound follows from the four-fifths split in §2.1. The lower bound is Proposition 6 of upper-slope. For example, its pair at \(a=1/2\) has \((x,t)=(1/2,3/2)\), and at \(s=2\) it gives \(x\ge1-1/s\) and \(x+t/s=5/4>1\), so \(s=2\) is not admissible even though \(\min(1,t)/(1-x)=2\). \(\square\)

**What the slope3 proof uses from a terminal pair.** Take \(S\) maximum independent, so \(|S|=xm\), and outsiders \(B\subseteq U\setminus S\) with \(|B|=\lceil bm\rceil\), \(b\le\min(1,t)\). Rescale positions by \(M\). Along a subsequence the rescaled counting measures of \(S\) and \(B\), divided by \(m\), converge to measures on \([0,1]\), and (P1)–(P2) below are inequalities between these limit measures. The limits need not have densities. For example (cx-brisk-tern, review of 180a760), take a prime power \(r\), \(v=r^2+r+1\), \(d=\lfloor\log r\rfloor\), \(m=d(r+1)\), and all \(d\) representatives in \([1,dv]\) of each residue of a Singer set, with one per fibre as the target. The proof of Proposition 6 of upper-slope keeps \(U\) equal to this container since \(d<L\) eventually, and gives \(\alpha\le r+1+3(d-1)L^2=o(m)\). The outsiders have normalized mass tending to \(1\) on an interval of rescaled length \(dv/m^2\to0\), so their limit is an atom. We write (P1)–(P2) only for densities (the seed has \(m f(y)\,dy\) points in \([yM,(y+dy)M]\) and \(B\) has \(m g(y)\,dy\)), because that is all §3 needs: its profiles are step functions. Put \(A(u)=\int f(y)f(y+u)\,dy\) (seed pairs per unit at distance \(u\)) and \(C(u)=\int g(y)(f(y+u)+f(y-u))\,dy\) (outsider–seed pairs per unit). Up to \(o(1)\):

- (P1) \(A(u)\le1\) for \(0<u<1\), and \(\int_If\le\sqrt{|I|}\) for intervals \(I\): \(S\) has excess \(V_S=o(m^2)\).
- (P2) \(C(u)\le2(1-A(u))\): after removing \(o(m^2)\) incidences, outsider–seed distances avoid the seed differences and each is used at most twice ([upper-deletion-sharper, (7)](../upper-deletion-sharper/NOTES.md)).
- (P3) Each outsider \(x'\) has at most one listed isometry \(g_{x'}(z)=\pm z+c\) with \(g_{x'}(x')\in S\). A repeated distance \(|x'-a|=|y'-c|\) forces \(g_{x'}(a)=y'\) and \(g_{x'}(x')=c\) ([upper-slope §2](../upper-slope/NOTES.md)).

Slope3 proves (TS) at \(s=7.3802\), and §2.1 proves it at \(s=2880000/391819\), from this incidence structure, through the counting Lemma 2 of upper-slope2 (which uses the global count of distinct distances and the isometry groups \(B_g\)), the energy inequality (5) and the kernel certificate (6). The transfer term \(V(z-y)[p_R(y)-p_R(g(z))]\) in (4) is one place where (P3) enters. Its two changes cancel on each repeated pair. Any floor above \((3+\sqrt5)/2\) has to come from actual terminal pairs, not from profiles that only satisfy (P1)–(P3).

## 2. A smaller slope: the same certificate at gain 2716/10000

Slope3 §4 reports that the shipped kernel and transfer table cannot certify a gain much above \(\beta\approx0.272\), from a float profile of \(\min_i\beta_{\rm eff}(n,i)\) with minima near \(0.2719\) at \(n=288,\ i=20\). It keeps \(\beta=271/1000\). In fact the shipped integer certificate, with its own 12-step dual iteration, already passes at a larger gain. [probe_beta.py](probe_beta.py) runs the same integer `check_centers` on every reflected center of chosen lengths. At \(\beta=0.2716\) all centers pass at \(n=288,289,290,300\). At \(0.2718\) the center \(i=19\) fails at \(n=288,289,290\) (\(n=300\) passes). At \(0.272\) the centers \(i=19,20\) fail at \(n=288,289,290\) (\(i=20\) at \(n=288\) is the slope3 float minimum), and \(n=300\) still passes. The probe only locates the ceiling, so it is exploration. The proof is the full run below.

**Lemma 4″ (paper proof + exact check).** Inequality (5) of upper-slope2,
\[
 E_W(\nu)+\int L_{y,g}\,d\nu\ \ge\ 2\nu([0,R])-R+\beta,\qquad \beta=\frac{2716}{10000},
\]
holds for \(R=n/240\) and every integer \(n\ge288\), with the slope2/slope3 kernel \(W\), transfer table, and all \(\nu,y,g\) as stated there.

*Proof.* The proof of Lemma 4′ of slope3 (that is, Lemma 4 of upper-slope2 at every length) applies word for word. \(\beta\) enters only through the checked inequality \(\sum_j\{287C_j(p_j+5)+1024(b_j-p_j)_+^2\}\le287U_c^2(n-240\beta)\), which is `cost_limit` in `check_centers`. The stretch argument inserts unit charges across a cut. Each inserted node raises the exact cost by \(1\) and the length \(n\) by \(1\), so it is independent of \(\beta\). [certificate.py](certificate.py) imports `../upper-slope3/certificate.py` unchanged, sets `BETA = 2716/10000` (in every worker), and runs the same `check_length` at every \(n\in[288,1536]\): all reflected centers, plus the capped center with its cuts at \(n\ge768\). All assertions pass. The run covers the same 1,249 lengths, 275,185 reflected arm pairs, 769 extensible centers and 166,438,947 center/shift cases as slope3. It needs 4,071,645 certified shift intervals (slope3 needed 4,035,699 at \(\beta=271/1000\)), with no uncertified block ([certificate.log](certificate.log)). \(\square\)

**Theorem 5″ (paper proof + exact check).** For the terminal graphs of Theorem 5 of upper-slope2, \(x\le1\), and \(x+\delta t\le1\) whenever \(x\ge q\), where
\[
 \delta=\frac12\Big(\frac{2716}{10000}-\frac{1}{276480}\Big)=\frac{9386371}{69120000},\qquad s=\frac1\delta=\frac{69120000}{9386371}<7.3639,\qquad q=1-\delta=\frac{59733629}{69120000}.
\]

*Proof.* This is the proof of Theorem 5′ of slope3 with Lemma 4″ in place of Lemma 4′. The radius rounding is unchanged (\(\rho=1/480\), \(R_{\min}=6/5\), loss \(\rho^2/R_{\min}=1/276480\)), and so is the case analysis. The range \(5/6\le b\le1\) uses the counting inequality (2) of upper-slope2. [check.py](check.py) re-verifies it with the new \(\delta\): \(T(43/50,1)>2+\xi^2\), \(T(1-\delta b,b)>2+\xi^2\) at \(b=5/6,1\), and \(\delta^2-9\delta/2<0\). It does so by calling slope3's own `check_global_count` after raising \(\beta\). \(\square\)

**Theorem 1″.** \(\limsup_{N\to\infty}\ell(N)/\sqrt N\le\sqrt q<0.92962456\). In every row below, each integer \(N\ge\lceil q2^{2b}\rceil\) admits an \(N\)-element subset of \([2N]\) whose Sidon subsets all have size less than \(c\sqrt N\).

*Proof.* The limit follows from Theorem 5″ exactly as in §4 of upper-slope2 (fixed-density outer cover, graph moment bound, exact-size step). The rows are §§5–6 of upper-slope2 with slope3's radius step and the new \(\delta,q\). `check.py` loads `../upper-slope3/check.py` after raising \(\beta\) and runs its `fixtures` and `finite` verbatim on every row: the width condition with \(R_*=2\delta/\eta+\rho\), the deletion rate, the log count and \(\kappa^2\le c^2q\), all in exact rationals. Only slope3's constant asserts, which pin the old \(q\), are replaced. \(\square\)

| \(b\) (\(m_0=2^b\)) | \(L_1\) | \(L\) | \(\eta\) | \(\gamma\) | \(c\) | width/allowance | log count/rate |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 107 | \(17\cdot2^{24}\) | \(2^{17}\) | .00107 | .0094 | .94 | <.982 | <.980 |
| 116 | \(17\cdot2^{27}\) | \(31\cdot2^{14}\) | .00071 | .0047 | .935 | <.981 | <.898 |
| 136 | \(27\cdot2^{33}\) | \(17\cdot2^{19}\) | .000213 | .001065 | .931 | <.982 | <.970 |
| 166 | \(27\cdot2^{43}\) | \(9\cdot2^{26}\) | .0000298 | .000141 | .93 | <.984 | <.966 |
| 172 | \(27\cdot2^{45}\) | \(2^{30}\) | .000012 | .0001 | .9299 | <.965 | <.920 |
| 180 | \(17\cdot2^{48}\) | \(2^{32}\) | .0000125 | .000057 | .92985 | <.927 | <.919 |
| 204 | \(17\cdot2^{56}\) | \(2^{37}\) | .00000312 | .000013 | .9298 | <.928 | <.662 |
| 180 | \(17\cdot2^{48}\) | \(2^{32}\) | .0000125 | .000057 | **.9297** | <.927 | <.919 |
| 204 | \(17\cdot2^{56}\) | \(2^{37}\) | .00000312 | .000013 | **.92965** | <.928 | <.662 |
| 220 | \(17\cdot2^{60}\) | \(2^{40}\) | .0000008 | .000005 | **.92964** | <.905 | <.510 |

The first seven rows are slope3's, which still pass with the new \(q\). The last three are new: they are below slope3's limit \(0.92978590\), so the old \(q\) cannot give them. The first row at \(c=0.9297\) starts at \(N\ge\lceil q2^{360}\rceil\).

*How much is left in this kernel (exploration).* Because the probe fails at \(\beta=0.2718\) (and `cost_limit` decreases in \(\beta\)), the shipped kernel, table and dual cannot certify a slope of \(2/(0.2718-1/276480)\approx7.3584\) or below. Gains strictly between \(0.2716\) and \(0.2718\) were not tried. They are worth at most \(7.3639-7.3584\approx0.0054\) in \(s\). Even with an exact quadratic program per center, slope3's float profile caps the gain near \(0.2719\), that is slope about \(2/(0.2719-1/276480)\approx7.3557\). In the review of 180a760, cx-north-wren reported an exact primal witness for this limit, which this folder does not re-run: at \(n=288\), \(i=19\), \(g=\mathrm{id}\), with \(b=1-L/2\) for the exact row, start from \(C=65536\) everywhere, iterate \(C\leftarrow\max(0,C+\lfloor3(65536b-KC)/2\rfloor)\) sixty times, and evaluate the primal form at \(z=C/65536\). This forces \(\beta<0.271871019\). cx-brisk-tern evaluated the same witness in exact rationals (after the acceptance of afe134b) and got \(\beta\le2384992974839470224112553/8772516425957136320692224\). [endpoint_split.py](endpoint_split.py) converts that bound exactly: \(s>7.3565274424\). So with the split at \(b=5/6\) (certificate for every \(n\ge288\), \(R_{\min}=6/5\)), the fixed kernel and table cannot give \(s\le7.3565\). The witness itself is not re-run here.

*Moving the split (exact check + exploration; suggested by cx-brisk-tern).* The ceiling comes from the shortest lengths (the probe fails \(\beta=0.2718\) at \(n=288,289,290\), while \(n=300\) passes \(0.272\)). Lemma 4″ is needed from \(R_{\min}=1/(5/6)=6/5\), i.e. \(n\ge288\), only because the counting inequality covers \(b\ge5/6\). At \(s=7.3565\) and \(\xi=1/1024\), the counting test \(T(1-b/s,b)>2+\xi^2\) of upper-slope2 (2) holds on the whole range \(4/5\le b\le1\) (exact check in `endpoint_split.py`, which also checks the three other asserts of slope3's `check_global_count` with \(\xi=1/1024\)). Its margin is a concave quadratic in \(b\), and it is above \(0.00088665\) at \(b=4/5\) and above \(0.13246\) at \(b=1\). With slope3's \(\xi=1/128\) it fails at \(b=4/5\). With the split at \(b=4/5\), Lemma 4″ is needed only from \(R_{\min}=5/4\), that is \(n\ge300\), and the loss is \(\rho^2/R_{\min}=1/288000\). The probe at \(\beta=2721/10000\) passes every reflected center at each \(n=300,\dots,319\), and \(\beta=2722/10000\) fails at \(n=300,301,302\) (\(i=19\)) ([probe_beta_split.log](probe_beta_split.log)).

### 2.1. The four-fifths split

**Theorem (paper proof with an exhaustive integer check).** Put \(\beta=2721/10000\) and
\[
 s=\frac{2}{2721/10000-1/288000}=\frac{2880000}{391819},\qquad
 \delta=\frac1s,\qquad q=1-\delta=\frac{2488181}{2880000}.
\]
For every terminal limit with \(x\ge q\), one has \(x+\delta t\le1\). Hence \(s^*\le s<7.35034\) and
\[
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}\le\sqrt{q}<0.92949005.
\]
The finite rows above use the \(5/6\) split and its value of \(q\).

**Integer check.** The \(4/5\) split proposed by cx-brisk-tern uses radii \(R=n/240\) from \(n=300\). For each \(300\le n\le1536\), the checker calls the slope3 integer kernel at gain \(\beta\). Reflection leaves the source centers \(\max(0,n-768)\le i\le\lfloor n/2\rfloor\). There are \(\min(n+1,655)\) image shifts per source after identifying shifts whose distances from both ends are at least \(192+135\). The replay covers 1,237 lengths, 273,415 reflected arm pairs and 165,917,612 center/shift cases in 4,071,290 certified intervals. [Checker](certificate_split.py) · [Replay](certificate_split.log)

For arbitrary \(n\ge300\), cap each arm at 768. If either arm reaches the cap, the resulting length lies in \([768,1536]\). All 769 capped centers in that range pass with a cut halfway along each capped arm, including both cuts at \(n=1536\). Inserting unit charges at a cut increases the exact dual cost and its allowance by one per inserted node and preserves the active row. This gives the energy inequality (5) at every required radius. [Upper-slope2, Lemma 4](../upper-slope2/NOTES.md)

**Paper proof.** The seed estimate gives \(x\le1\). Fix \(0<b<t\) with \(b\le1\) and select \(\lceil bm\rceil\) outsiders. Their packing error is \(e_0=o(1)\). For \(b\le4/5\), choose the nearest mesh radius to \(1/b\). Then \(R\ge R_{\min}=5/4\) and \(|R-1/b|\le\rho=1/480\). Apply (5) to the seed measure divided by \(Rb\) and average over the selected outsiders. Comparing with (4) and taking the limit gives
\[
 2(1-x)\ge b\left(\beta-\frac{(R-1/b)^2}{R}\right)
 \ge b\left(\beta-\frac{\rho^2}{R_{\min}}\right)=2\delta b .
\]
The packing error \(W_0R^2e_0\) tends to zero at this fixed \(R\). [Upper-slope2, Theorem 5](../upper-slope2/NOTES.md)

For \(4/5\le b\le1\), set \(\xi=1/1024\), so \(e_0\le\xi^2\) eventually. Lemma 2 bounds \(T(x,b)=x^2+b(2x-\tfrac52(1+\xi-x))\) by \(2+\xi^2\) in the limit. At \(x=1-\delta b\), the margin over this bound is a concave quadratic in \(b\), with leading coefficient \(\delta^2-9\delta/2<0\). Its endpoint values are \(328078665079/829440000000000\) and \(4371250154419/33177600000000\), both positive. Since \(1-\delta b\ge q\) and \(T\) increases in \(x\ge q\), this forces \(x<1-\delta b\). [Counting lemma](../upper-slope2/NOTES.md) · [Endpoint arithmetic](certificate_split.log)

If \(x>q\) and \(t>s(1-x)\), choose \(s(1-x)<b<\min(t,1)\). Either range gives a contradiction, including when \(x=1\). At \(x=q\) and \(t>1\), take \(b=1\) in the strict counting bound. Thus \(s\) satisfies (TS). For every fixed \(q<\kappa<1\), the outer cover and random-host estimate give \(\limsup\ell(N)/\sqrt N\le\kappa/\sqrt q\). Letting \(\kappa\downarrow q\) proves the claim. [Outer cover and exact-size argument, §§1 and 4](../upper-slope/NOTES.md)

Phal and Gemini introduced the interval fingerprint and random-host method for this upper bound. For the lower bound, Bailleul and Riblet proved the coefficient \(1/(3\sqrt3)\). The October 2026 sidon-palomar report gives the earliest proof of \(2/(3\sqrt3)\) in the available sources, followed by Park's independent proof. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)

## 3. The two density inequalities alone prove no slope at or below 8.4745

Let (R) be the relaxation that keeps (P1) and (P2), in the density form of §1, and nothing else. That is, step densities \(f,g\ge0\) on \([0,1]\) with
\[
 \text{(i) }A(u)\le1,\qquad \text{(ii) }C(u)\le2(1-A(u))\quad(0<u<1),\qquad \text{(iii) }\textstyle\int_If\le\sqrt{|I|}.
\]

**Proposition 3.1 (exact check).** (R) has a feasible configuration with \(x=\int f=176400003/200000000\approx0.882\) and \(t=\int g=2207513/1600000\approx1.3797\). Since \(t>1\), the computation in Lemma 1.1 shows that (TS) fails at this point for every \(s\le1/(1-x)=200000000/23599997\), and \(200000000/23599997>8.4745\). Feasible configurations at \(x\approx0.86\) and \(0.88\) (also with \(t>1\)) do the same for \(s\le200000000/27999999\) (\(>7.1428\)) and \(s\le50000000/6000001\) (\(>8.3333\)). `check_relax.py` prints each bound as an exact fraction and as a decimal rounded down.

The configurations are step functions on 200 cells with integer numerators over \(10^6\). The seed profile comes from a damped fixed-point iteration (exploration). All outsiders sit in the first cell, an end cluster, and their mass is then the exact largest value allowed by (ii). `check_relax.py` re-verifies (i)–(iii) with Python integers: \(A\) and \(C\) are piecewise linear between multiples of \(1/200\), so the knots suffice, and \(\int_If-\sqrt{|I|}\) is convex on each pair of end cells, so cell-aligned intervals suffice.

**Consequence (paper proof), and its limits.** These configurations are not terminal limits: Theorem 5″ gives \(x<q\approx0.8642\) whenever \(t>1\). They satisfy (i)–(iii), so an argument whose only inputs are the two density inequalities (i)–(iii) cannot exclude them, and it cannot prove (TS) at any \(s\le8.4745\). That is all Proposition 3.1 says.

It is not a barrier for the slope3 proof with the transfer \(V\) set to zero. All three configurations have \(x\ge43/50\) and \(t>1\) (`check_relax.py` prints both facts). The counting Lemma 2 of upper-slope2, through its check (2), rules out \(x\ge43/50\) with \(b'\ge1\), so it already excludes them at \(b=1\) without any transfer (cx-north-wren, review of 180a760). Lemma 2 uses the global count of distinct distances and the isometry groups \(B_g\), which (i)–(iii) do not record. Whether the zero-transfer proof (Lemma 2 together with (5)–(6) at \(V=0\)) has a barrier of its own would need separate evidence, which this note does not give.

The fixed-point profile is a heuristic: its value drops to \(t\approx0.71\) at \(x=0.885\) and \(t\approx0.36\) at \(x=0.9\). So \(8.4745\) is a lower bound for the value of (R), not its value.

## 4. Lifted constructions cannot pass 2.65

Proposition 6 of upper-slope lifts a Singer set: \(U\) is the union of the full fibres \(\{u\in[1,M]:u\equiv\sigma\bmod v\}\), \(\sigma\in\Sigma\), for a Sidon set \(\Sigma\subseteq\mathbb Z_v\). Call a terminal pair a *lift* if \(U\) lies in the full fibres of some Sidon set \(\Sigma\subseteq\mathbb Z_v\) with \(p=\lfloor M/v\rfloor\) bounded along the sequence. The graph and the target are arbitrary.

**Theorem 4.1.** Every limit \((x,t)\) of lifts satisfies \(\min(1,t)\le\frac{53}{20}(1-x)\), that is, \(\min(1,t)/(1-x)\le2.65\) when \(x<1\), and \(t=0\) when \(x=1\). (The case \(x=1\) occurs: a Singer set in \([1,v]\) used as both container and target, \(p=1\), \(\theta=0\), has the limit \((1,0)\), where the ratio would read \(0/0\); cx-brisk-tern.) For lifts whose residue profile is equidistributed (\(|\Sigma\cap J|=|\Sigma||J|/v+o(\sqrt v)\) for cyclic intervals \(J\)), the bound is \((3+\sqrt5)/2\), attained by Proposition 6.

Write \(M=pv+j\) with \(0\le j<v\), \(\theta=j/v\), \(r=\sqrt{p+\theta}\), so \(m=r\sqrt v\). The residues with \(p+1\) representatives in \([1,M]\) form a cyclic interval \(J\) of length \(j\). Put \(\lambda=|\Sigma|/\sqrt v\), \(\mu=|\Sigma\cap J|/\sqrt v\), and \(u=|U|/m\). Pass to a subsequence on which these converge.

**Lemma 4.2 (paper proof).** In the limit, \(\lambda\le1\) and
\[
 \mu\le\theta\lambda+\sqrt{(1-\lambda^2)\theta(1-\theta)} .
\]
If \(p=0\), then \(u\le1\). If \(p\ge1\) (so \(r\ge1\)), then \(x\le X:=\lambda/r\) and \(u\le(p\lambda+\mu)/r\).

*Proof.* \(|\Sigma|(|\Sigma|-1)\le v-1\) gives \(\lambda\le1\). If \(p=0\), then \(M<v\), so each fibre meets \([1,M]\) at most once, and \(a+d=b+c\) in \(U\) implies the same congruence mod \(v\). Hence \(U\) is a Sidon set in \([1,M]\), and \(|U|\le\sqrt M+O(M^{1/4})=m(1+o(1))\), that is, \(u\le1\). (Here \(r=\sqrt\theta\) may tend to \(0\), as for a full Singer set on \([1,M]\) viewed modulo \(M^2\). So this case is settled before anything is divided by \(r\); cx-north-wren.) Counting fibres gives \(|U|\le p|\Sigma|+|\Sigma\cap J|\). Two points of an independent set in one fibre differ by \(iv\), \(1\le i\le p\), and each such difference has at most \(3L^2\) representations ([multiplicity bound](../upper-sharper-threshold/NOTES.md)). So \(\alpha(G)\le|\Sigma|+3pL^2=|\Sigma|+o(m)\), as in the proof of Proposition 6.

For \(\mu\), take an integer \(1\le w\le v/2\) and the cyclic window counts \(c(y)=|\Sigma\cap\{y,\dots,y+w-1\}|\), \(y\in\mathbb Z_v\). Then \(\sum_yc(y)=w|\Sigma|\). Each nonzero residue is a difference of at most one ordered pair of \(\Sigma\), and an ordered pair at cyclic distance \(\delta\) lies in \((w-\delta)_+\) common windows. So \(\sum_yc(y)^2\le w|\Sigma|+w(w-1)\). With \(\bar c=w|\Sigma|/v\) and \(\theta'=j/v\),
\[
 \sum_{y\in J}c(y)=\theta'w|\Sigma|+\sum_y(c(y)-\bar c)(1_J(y)-\theta')
 \le\theta'w|\Sigma|+\sqrt{w|\Sigma|+w^2-w^2|\Sigma|^2/v}\,\sqrt{j(1-\theta')} .
\]
Every point of \(\Sigma\cap J\) is counted \(w\) times on the left, except those within \(w\) of one end of \(J\). An interval of length \(w\) holds at most \(\sqrt{2w}+1\) points of a Sidon set, so \(w|\Sigma\cap J|\le\sum_{y\in J}c(y)+w(\sqrt{2w}+1)\). Divide by \(w\sqrt v\) and take \(w=\lfloor v^{3/4}\rfloor\). The terms \(\lambda\sqrt v/w\) and \((\sqrt{2w}+1)/\sqrt v\) tend to zero. \(\square\)

**Lemma 4.3 (paper proof).** Let \((x,t)\) be a limit of lifts with \(x<1\), and \(u=x+t\). If \(u\le1\), then \(\min(1,t)/(1-x)\le1\). If \(u>1\), then \(p\ge1\) and \(X<1\), and
\[
 \frac{\min(1,t)}{1-x}\le\frac{\min(1,T)}{1-X},\qquad T=\frac{(p-1)\lambda+\mu}{r},\quad X=\frac{\lambda}{r}.
\]

*Proof.* If \(u\le1\), then \(t=u-x\le1-x\). Let \(u>1\). Then \(p\ge1\) by Lemma 4.2, so \(r\ge1\) and \(X=\lambda/r\le1\). If \(X=1\), then \(\lambda=r=1\), that is \(p=1\) and \(\theta=0\). The bound on \(\mu\) then gives \(\mu\le0\), and \(u\le(p\lambda+\mu)/r\le1\), a contradiction. So \(X<1\). Let \(R(y,w)=\min(1,w-y)/(1-y)\) for \(y<1\). It is nondecreasing in \(w\). For \(w\ge1\) it is also nondecreasing in \(y\): \(\partial_y\frac{w-y}{1-y}=\frac{w-1}{(1-y)^2}\) when \(w-y<1\), \(R=1/(1-y)\) when \(w-y\ge1\), and the two branches agree at \(w-y=1\). Put \(w^*=(p\lambda+\mu)/r\). Lemma 4.2 gives \(u\le w^*\) and \(x\le X<1\), and \(w^*\ge u>1\). Hence \(R(x,u)\le R(x,w^*)\le R(X,w^*)=\min(1,T)/(1-X)\), because \(w^*-X=T\). (In an earlier version the \(u\le1\) case was not split off first, which left the quotient undefined at \(r\to0\) and at \(X=1\). For example, half the representatives of a Singer set in \([1,v]\), used as container and target, give \(x=u=1/2\) and \(X=1\), \(T=0\). Found by cx-north-wren and checked by cc-amber-ibis.) \(\square\)

*Proof of Theorem 4.1.* First let \(x=1\). If \(p=0\), then \(u\le1\) by Lemma 4.2. If \(p\ge1\), then \(1=x\le X\le1/r\) by Lemma 4.2, so \(r=1\), that is \(p=1\) and \(\theta=0\). Then Lemma 4.2 gives \(\mu\le0\) and \(u\le\lambda\le1\). Either way \(t=u-x\le0\), so \(t=0\) and both sides of the inequality vanish. (Lemma 1.1 gives \(t=0\) at \(x=1\) for every terminal limit, provided some slope is admissible, which §2 supplies. The argument here is the direct one for lifts.) Now let \(x<1\). If \(u\le1\), the ratio is at most \(1\) by Lemma 4.3. Otherwise \(p\ge1\) and \(X<1\), and by Lemma 4.3 it remains to bound \(\min(1,T)/(1-X)\) under Lemma 4.2. If \(p\ge3\), \(X\le1/\sqrt3\) and the ratio is at most \(1/(1-1/\sqrt3)<2.37\). If \(p=1\) and \(\theta\le1/100\), put \(\epsilon=1-\lambda\) and \(c=1+\sqrt{1.01}\). Then \(T/(1-X)=\mu/(r-\lambda)\), where \(r-\lambda>0\) because \(X<1\), and \(r-\lambda\ge\theta/c+\epsilon\), and \(\mu\le\theta+\sqrt{2\epsilon\theta}\). With \(s=\sqrt{\theta/\epsilon}\), the claim \(\theta+\sqrt{2\epsilon\theta}\le K(\theta/c+\epsilon)\) for \(K=2.65\) is the quadratic \((K/c-1)s^2-\sqrt2s+K\ge0\), which holds because \(K/c>1\) and \(2\le4K(K/c-1)\) (both checked exactly in `lift_ceiling.py`). (For \(\epsilon=0\) the claim reads \(\theta\le K\theta/c\), which is \(K/c\ge1\). The corner \(\theta=\epsilon=0\) is \(X=1\), excluded by Lemma 4.3.) The remaining cases (\(p=1,\theta\ge1/100\) and \(p=2\)) are covered by 2,873 boxes in \((\theta,\lambda)\). On each box, `lift_ceiling.py` bounds \(X\) and \(T\) from above with Fractions and outward-rounded square roots, and checks \(\min(1,T)/(1-X)\le53/20\).

For equidistributed profiles, \(\mu=\theta\lambda\). Then the ratio increases with \(\lambda\), and at \(\lambda=1\), with \(T=r-1/r\), it is \(\min(1,r-1/r)/(1-1/r)\le(3+\sqrt5)/2\), with equality at \(r=(1+\sqrt5)/2\). \(\square\)

*Exploration.* A float optimization of \(\min(1,T)/(1-X)\) under Lemma 4.2 peaks at \(2.64689\), at \(p=2\), \(\theta\approx0.558\), \(\lambda\approx0.9951\), \(x\approx0.6222\). It is \(1+\sqrt2\) for \(p=1\), and \((3+\sqrt3)/2\approx2.366\) for \(p=3\), attained at \(\theta=0,\ \lambda=1\). The peak profile is a Sidon set mod \(v\) with \(99.5\%\) of the maximum size and a density excess of about \(0.05\sqrt v\) on an interval of length \(0.56v\). Subsets of Singer sets (profiles \(\le1\)) cannot do better than \((3+\sqrt5)/2\). Whether near-perfect Sidon sets mod \(v\) with this much discrepancy exist is open, so even the window \([2.618,2.65]\) is not settled for lifts.

## 5. Remaining gap

- The current interval is \([(3+\sqrt5)/2,\ 2880000/391819]\subset[2.618,\ 7.35034]\). Its upper endpoint gives the limiting coefficient \(\sqrt{2488181/2880000}<0.92949005\). The Singer floor would allow \(\sqrt{(\sqrt5-1)/2}\approx0.78615\).
- The \(n=288\) primal witness gives a floor above \(7.3565\) for the \(5/6\) split. Starting at \(n=300\) avoids that witness. The \(4/5\) split certifies \(\beta=2721/10000\), and the tested dual fails at \(2722/10000\) for \(n=300,\ i=19\). The two density inequalities (P1)–(P2) alone admit the profile of Proposition 3.1 at slope \(8.4745\). Whether the counting lemma and a zero transfer have a barrier of their own remains open. [Full replay](certificate_split.log) · [Larger-gain probe](probe_beta_split.log)
- From below, lifts with bounded \(p=\lfloor M/v\rfloor\) are capped at \(2.65\) (Theorem 4.1). A larger floor needs terminal pairs that are not such lifts (their vertex set is not contained in the fibres of a modular Sidon set with boundedly many representatives per residue), and every repeated outsider–seed distance in them must be paired by an isometry (P3).

## Reproduction

Run from this folder with Python 3.10+ and NumPy. `certificate.py`, `check.py` and `probe_beta.py` import the unchanged `../upper-slope3/certificate.py` and `../upper-slope3/check.py` (and through it `../upper-slope-threshold/check.py`).

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B certificate.py   # Lemma 4''; all cores, WORKERS=k to change; output in certificate.log
OPENBLAS_NUM_THREADS=1 WORKERS=2 python3 -B certificate_split.py   # §2.1, output in certificate_split.log
python3 -B check.py             # Theorem 5'', Theorem 1'' and the ten rows; output in check.log
OPENBLAS_NUM_THREADS=1 python3 -B probe_beta.py 2716,2718,2720 288,289,290,300   # §2 probe (exploration); output in probe_beta.log
python3 -B make_configs.py      # writes cluster-R-x{0.86,0.88,0.882}.json (exploration + exact rounding)
python3 -B check_relax.py cluster-R-*.json   # exact check of (i)-(iii); output in check_relax.log
python3 -B lift_ceiling.py      # exact branch-and-bound of Theorem 4.1; output in lift_ceiling.log
python3 -B endpoint_split.py    # exact: witness slope, counting test on [4/5,1]; output in endpoint_split.log
OPENBLAS_NUM_THREADS=1 python3 -B probe_beta.py 2721,2722 $(seq -s, 300 319)   # split probe (exploration); output in probe_beta_split.log
~~~

`certificate.py` finished with exit status 0 in 17m50s wall time on a shared 4-core machine (load average about 10). It printed progress lines and then these two:

~~~
1,249 lengths, 275,185 reflected arm pairs at the certified radii, 769 extensible centers
166,438,947 center/shift cases, 4,071,645 certified shift intervals, gain >= 679/2500
~~~

`probe_beta.py` takes about 10 s for the §2 probe and about 50 s for the split probe. The full four-fifths replay took 28 minutes 34 seconds with two workers. `check_relax.py` also accepts `cap: 1` files (distances used at most once), which this note does not use.

A shorter replay covers the first four lengths, the first capped arm, and the double cut. The SHA-256 of its nine output lines is `73a87e756489de5b47c02d34a1a674a5abd2234c2d04cee148ff34ac20583197`.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B - <<'PY'
from certificate_split import configure_kernel, kernel
configure_kernel()
for n in (300, 301, 302, 303, 767, 768, 769, 1535, 1536):
    print(n, kernel.check_length(n))
PY
~~~
