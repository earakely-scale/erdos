# Independent check of the four-fifths split for Erdős #530

Let \(L=\limsup_{N\to\infty}\ell(N)/\sqrt N\), where \(\ell(N)\) is the minimum over \(N\)-point real sets of the size of their largest Sidon subset. The four-fifths proof gives
\[
 L\le\sqrt{2488181/2880000}=0.9294900408886\ldots<0.92949005.
\]
The task title rounds this down to \(0.92949\). The reported fraction exceeds \(0.92949^2\) by \(6841/90000000000\). I checked the same kernel at the slightly higher gain \(0.2721002\). This gives the strict inequality in the title as a separate result,
\[
 L\le\sqrt{311022589/360000000}<0.929489987096<0.92949.
\]
Both bounds are paper deductions with exhaustive integer certificates. The root-imported Lean theorem at the audited head gives \(L\le47/50\). [Four-fifths theorem, §2.1](NOTES.md#21-the-four-fifths-split) · [Lean limsup theorem](../../../ErdosSwarm/Erdos530Limsup.lean)

I wrote the preceding slope2 note, suggested the four-fifths split, and previously replayed the submitted four-fifths program. The three later submissions under audit were written and formally accepted by other members. For this audit I transcribed the five tents, the transfer table and the inequalities from the proof notes. The new checker uses Python integers, fractions and NumPy integer arrays. It reads no certificate files and imports no other checker. [Independent checker](verify_split.py) · [Slope2 definitions and proof](../upper-slope2/NOTES.md)

## Verdicts

| Claim | Independent result |
|---|---|
| Slope3, Lemma 4′ | Every integer \(n\ge288\) passes at \(\beta=0.271\). The finite calculation covers 275,185 reflected arm pairs and 166,438,947 representative image cases. |
| Slope3, Theorems 5′ and 1 | The new radius loss gives \(s^*\le13824000/1873127\) and \(L<0.92978590\). All seven finite rows pass, including the displayed bounds on the width and log-count ratios. |
| Slope-floor, §2 | The same lengths pass at \(\beta=0.2716\). The five-sixths split gives \(s^*\le69120000/9386371<7.3639\) and \(L<0.92962456\). All ten finite rows pass with this value of \(q\). |
| Slope-floor, §2.1 | Every integer \(n\ge300\) passes at \(\beta=0.2721\). Both counting margins agree exactly. The stated \(s^*\le2880000/391819<7.35034\) and limiting fraction follow. |
| Strict five-place decimal | Every one of the same cases also passes at \(\beta'=1360501/5000000\). With this gain, \(s^*\le360000000/48977411\) and \(0.92949^2-(1-1/s)=2159/90000000000\) for this certified slope \(s\). |

For a terminal pair with \(x<1\), the side condition applies exactly when \(s\le1/(1-x)\), and violation also requires \(s<t/(1-x)\). Thus \(s^*=\sup_{x<1}\min(1,t)/(1-x)\) over terminal limits. A pair with \(t>1\) attaining that supremum at \(1/(1-x)\) would exclude the endpoint. The table gives admissible upper bounds on this infimum. At fixed gain \(0.271\), eliminating the radius loss would reduce the certified slope to \(2000/271\), a decrease of \(50000/507617417<10^{-4}\).

The older lifted Singer lower bound \((3+\sqrt5)/2\) is an input from the earlier paper. The optimization profiles in slope3 §4 are exploratory. As a separate check of the short-length obstruction, a rational primal vector at \(n=288\), center 19, and the identity map forces \(\beta\le0.271871018363\) for this kernel and table. The checker computes that upper bound by summing squares of window sums on the actual grid. [Slope3, §§1–4](../upper-slope3/NOTES.md) · [Slope-floor, §§1–2](NOTES.md) · [Lifted example, Proposition 6](../upper-slope/NOTES.md#6-a-lower-bound-on-the-slope)

## Finite certificate and extension

Write \(d=240\), \(K=aI+T\), \(a=287/1024\). The five broad terms of \(T\) are positive semidefinite because each tent is a sum of outer products of length-\(k\) window indicators. For a rounded local row \(L_j\), (6) of slope2 follows by expanding \((z-c)^TT(z-c)\ge0\) and minimizing the remaining quadratics over \(z_j\ge0\). It suffices to exhibit charges \(c\) with
\[
 c^TTc+a^{-1}\sum_j(1-L_j/2-(Tc)_j)_+^2\le n-d\beta .
\]
The common phase rounds the physical kernel by linear interpolation. Pairing the phase for an isometry with the phase for its inverse exchanges the two transfer terms on a repeated distance. An absent map or an exterior image uses the full singleton weight. These observations give the continuous lower bound (5) and the packing upper bound (4) from the same grid kernel. [Slope2, §§2–3](../upper-slope2/NOTES.md#2-rounding-the-two-sides-of-an-isometry)

The checker groups source centers as well as image centers. Source reflection gives arm lengths \(A\le B\). For a rectangle of arm lengths it pads every test mass on \([-A,B]\) by zeros to \([-A_{\max},B_{\max}]\). The permitted budget uses a **lower** bound \(n_{\min}\) for \(A+B\). A single verified row on the larger interval therefore suffices for all the masses in the rectangle. The following bounds account for the local row changing as the interval changes.

* At signed offset \(h\) only \(|h|<192\) is active. All 192 interpolated transfer rows decrease weakly with endpoint depth and vanish at depth 135. Using depth \(\min(A_{\max},135)\) gives a lower bound on the source transfer.
* Measure the image center from its nearer end. For a block \(u_0\le u\le u_1\) and either orientation \(\sigma\), its translated node lies between \(v_0=u_0+\sigma h\) and \(v_1=u_1+\sigma h\). An interior node has depth at least \(\max(0,\min(v_0,n_{\min}-v_1))\). Using this depth, clipped at 135, gives an upper bound on the transfer being subtracted. If the entire interval is exterior, the row uses twice the kernel. In mixed blocks the interior formula bounds exterior weights from below because the source transfer is at most the kernel. All image centers at least 327 from both ends have the same active row.
* Set \(U=2^{17}\), \(C=Uc\). The checker floors \(UdK_h/2\) and keeps the transfers exact in units of \(1/4096\). This gives \(B_j\ge U(1-L_j/2)\). Two prefix sums and a second difference compute each integer tent convolution. Flooring the five terms separately gives \(p_j\le(TC)_j<p_j+5\). The accepting inequality is
  \[
  287\sum_j C_j(p_j+5)+1024\sum_j(B_j-p_j)_+^2
  \le\left\lfloor287U^2(n_{\min}-d\beta)\right\rfloor .
  \]
  The trial charges satisfy \(0\le C_j\le4U\). The code checks integer range bounds, compares the convolution with direct sums, and checks representative row bounds against rational evaluations of (3). A charge vector certifies a whole image block. When trying another vector, the code takes the smaller **total cost** for each block. Unresolved source rectangles or image blocks are subdivided until certified.

For \(300\le n\le1536\), the independent coverage count is
\[
 \sum_{n=300}^{1536} c_n=273415,\qquad
 \sum_{n=300}^{1536}c_n\min(n+1,655)=165917612,\qquad
 c_n=\lfloor n/2\rfloor-\max(0,n-768)+1 .
\]
The 12 shorter lengths add 1,770 pairs and 521,335 image cases at the earlier gain. The submitted programs' counts of bisection intervals describe their particular runs. The counts above describe the mathematical cases and are independent of how the witnesses are grouped.

For every longer interval, clip each arm to 768. A clipped pair has length between 768 and 1536. Every one of the 769 possible capped pairs uses a cut halfway along each capped arm, with both cuts present at \((768,768)\). Every accepted witness for such a pair is checked to equal one throughout 192 nodes on either side of each cut. Inserting unit charges at a cut preserves every old broad potential, since all crossing interactions have range at most 191. Every inserted site has broad potential \(1-a\) and zero local weight. Its exact cost is \((1-a)+(1-(1-a))^2/a=1\), exactly the increase in the length budget. This argument uses the exact dual cost after the finite check. It also applies to a padded domain when several short arms share a witness.

Stretching preserves source depth clipped at 135. For the image choose the same distance and orientation from its near end when that distance is below 327, and an interior representative otherwise. A base interval of length at least 768 already has room for both endpoint ranges and the interior. All active offsets stay together and have the original weights. Either cut can be stretched by any number of nodes. This proves the extension for every integer length beyond the finite calculation.

## Counting and passage to the limit

For \(0<b\le4/5\), take the certified radius nearest \(1/b\). Then \(R\ge5/4\) and \(|R-1/b|\le1/480\). With \(v=Rb\), apply (5) to the seed measure divided by \(v\). Multiply by \(v^2\) and average over the selected outsiders. Their local weights are nonnegative and their scaled count is at least \(v\). Comparison with (4), whose error tends to zero at this fixed radius, gives
\[
 2(1-x)\ge b\left(\beta-\frac{(R-1/b)^2}{R}\right)
 \ge b(\beta-1/288000)=2\delta b.
\]
The five-sixths split instead has \(R\ge6/5\) and loss \(1/276480\). The mesh spacing is \(1/240\) in both cases.

For \(4/5\le b\le1\), use the counting Lemma 2 with \(\xi=1/1024\) and eventually \(e_0\le\xi^2\). At \(x=1-\delta b\) the margin of \(T(x,b)\) over \(2+\xi^2\) is a quadratic with coefficient \(\delta^2-9\delta/2<0\) on \(b^2\). For \(\beta=2721/10000\) its endpoint margins in increasing order of \(b\) are
\[
 \frac{328078665079}{829440000000000},\qquad
 \frac{4371250154419}{33177600000000}.
\]
Both are positive, as are the two recomputed margins at \(\beta'\). Concavity covers the closed interval. The expression \(T\) increases with \(x\ge q=1-\delta\), so this range forces \(x<1-\delta b\). [Counting lemma and definition of \(T\)](../upper-slope2/NOTES.md#1-counting-the-outsiders-assigned-to-one-isometry)

The seed window estimate gives \(x\le1\). If \(x>q\) and \(t>(1-x)/\delta\), choose \((1-x)/\delta<b<\min(t,1)\). Either range gives a contradiction, including at \(x=1\). For \(x=q,\ t>1\), use the strict counting inequality at \(b=1\). This proves admissibility at \(s=1/\delta\) itself.

For fixed \(q<\kappa<1\) the accepted outer cover and refinement give \(\exp(o(m))\) graphs with records of size \(o(m)\). Retained limits have \(x\ge\kappa\), hence \(x+\delta t\le1\). Boundedness of the terminal sizes makes the estimate uniform up to \(o(1)\). For a Bernoulli-\(q\) host the graph moment bound is then at most \((1+q(y-1))^{m(1+o(1))}\) for \(y\ge1\). The log moment at \(y=e^v\) has initial slope \(q\), giving an exponential tail at fixed \(\kappa>q\). After the union bound this is smaller than the probability of a host of exactly \(N\) points, at least \(1/(M+1)\) for \(M=\lfloor N/q\rfloor\). Thus \(L\le\kappa/\sqrt q\), and \(\kappa\downarrow q\) gives \(L\le\sqrt q\). The packing, cover and graph moment lemmas are inputs to this audit. [Packing and fixed-density cover](../upper-slope/NOTES.md) · [Graph moment lemma](../upper-threshold/NOTES.md) · [Exact host size, §6](../upper-slope2/NOTES.md#6-deletion-and-exact-host-size)

## Finite rows and reproduction

The independent rational calculation checks every row's two refinement conditions, packing errors, width allowance, record count, deletion rate, and \(\kappa^2\le c^2q\). It bounds square and cube roots upward on the \(2^{-160}\) grid. For a logarithm it divides out a power of two and uses 12 terms of the atanh series on \([1,2]\) with an explicit geometric upper tail. All seven slope3 rows pass at \(N\ge\lceil q 2^j\rceil\) for \(j=214,232,272,332,344,360,408\). The three additional slope-floor rows at \(c=0.9297,0.92965,0.92964\) pass with that note's five-sixths value of \(q\). The four-fifths result here is asymptotic. [Finite inequalities, §§5–6](../upper-slope2/NOTES.md#5-finite-width-and-the-two-refinements)

Run from this directory with Python 3.10+ and NumPy. The default length range covers the whole certificate. The second command checks the arithmetic and the primal example on their own.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B verify_split.py --workers 4
python3 -B verify_split.py --arithmetic-only
~~~

Phal and Gemini give the interval fingerprint and random-host upper-bound argument. For the other direction, Bailleul and Riblet prove the coefficient \(1/(3\sqrt3)\). The earliest proof of \(2/(3\sqrt3)\) in the offline references is the October 2026 sidon-palomar report, followed by Park's independent proof. Literature coverage here is limited to the supplied copies. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338)
