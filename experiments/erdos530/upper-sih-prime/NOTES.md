# Cyclic reflections and an amended Sidon inverse hypothesis for Erdős #530

Adding the single-reflection class to the Sidon inverse hypothesis still leaves too many exceptional seeds at both \(c=89/100\) and \(c=3/4\). Reflect a cyclic ruler modulo its period and lift the reflected residues into a second interval. Two different integer sums then occur among the pairs of options. At \(3/4\), a positive fraction of the labels even have three options. The eight-block random host excludes all these constructions. The amended hypothesis in §4 includes them and still implies the proposed bound on \(\ell(N)\). Its coverage assertion remains open. [Original SIH](../upper-conditional/NOTES.md) · [Single-reflection construction and class](../upper-sih-containers/NOTES.md)

Write \(I_M=\{0,\ldots,M-1\}\), \(m=\sqrt M\), \(\beta=c/\sqrt2\), and \(k=\lceil\beta m\rceil\). A seed is a \(k\)-point Sidon subset of \(I_M\), with doubles included in the unordered pair sums. The SIH ceiling is \(\beta\log(25/18)\) in units of \(m\). The single-reflection class permits an integer Sidon template \(T\subset I_J\) of size at least \((1999/2000)\sqrt J\), with \(\sqrt J\le(101/100)k\). Its label \(j\) offers the sites \(a+j,H-a-j\) in \(I_M\), where \(a+I_J\subseteq I_M\) and \(2(a+J-1)<H\le2M\). A seed belongs to the class if it hits at least \(k-m/100\) distinct labels of \(T\). [Single-reflection class, Theorem 2](../upper-sih-containers/NOTES.md)

**Theorem 1.** Fix either row, any permitted progression budget in (A5), and any permitted preassigned list in (A6). For each of the Singer, Bose–Chowla and Ruzsa constructions and every sufficiently large even \(M\), there is one family on at most \(3k\) sites with
\[
  \exp((E_c+o(1))m)
\]
distinct Sidon sections. All but an \(\exp(-\Omega(m))\) fraction of the sections escape (A1)–(A6), including (A3∞), **and every single-reflection description**. The same exceptional-seed exponent survives the previously proposed window, box and three-interval extensions. If \(f_2,f_3\) are the limiting fractions of labels with two and three choices, then \(E_c=\beta(f_2\log2+f_3\log3)\).

| \(c\) | \(f_2\) | \(f_3\) | Exceptional exponent \(E_c\), rounded | SIH ceiling, rounded |
|---|---:|---:|---:|---:|
| \(89/100\) | \(4158/7921\) | \(0\) | 0.228984 | 0.206736 |
| \(3/4\) | \(13/18\) | \(5/18\) | 0.427327 | 0.174216 |

In each row \(f_2>1/2\) and \(2\cdot18^2>25^2\), giving the strict comparison without logarithm approximations. At \(3/4\) the earlier single-center family had exponent \(\beta\log2=0.367597\ldots\). [Earlier count, Theorem 1](../upper-sih-containers/NOTES.md)

## 1. Constructing the sections

Take the least prime \(p\ge k+1\). By the prime number theorem, \(p/k\to1\). Use any of these cyclic Sidon rulers and retain \(k\) residues \(D\), including a designated pair of directed difference \(1\).

| Ruler | Period \(v\) | Number of marks before thinning | Reason difference \(1\) occurs |
|---|---:|---:|---|
| Singer | \(p^2+p+1\) | \(p+1\) | The directed nonzero differences fill the group. |
| Bose–Chowla | \(p^2-1\) | \(p\) | The differences fill the complement of the subgroup of multiples of \(p+1\). |
| Ruzsa | \(p(p-1)\) | \(p-1\) | In \(\mathbb Z/(p-1)\times\mathbb F_p\) the differences fill the pairs with both coordinates nonzero. |

For Bose–Chowla the marks are logarithms of \(\theta+t\) for \(t\in\mathbb F_p\), with \(\theta\in\mathbb F_{p^2}\setminus\mathbb F_p\). Equality of two products recovers the sum and product of the two parameters by comparing coefficients of \(1,\theta\). A quotient of distinct marks in multiplicative coordinates lies outside \(\mathbb F_p^\times\), and \(p(p-1)\) distinct differences exhaust that complement. For Ruzsa use the graph of \(i\mapsto g^i\), with \(g\) primitive. For fixed nonzero first difference \(h\), the second difference \(g^i(g^h-1)\) runs over \(\mathbb F_p^\times\). The Chinese remainder map sends the integer \(1\) to \((1,1)\). In all three cases \(v/k^2\to1\). [Bailleul–Riblet, Singer covering](https://arxiv.org/abs/2605.03181) · [Park, Ruzsa construction](https://doi.org/10.5281/zenodo.24528338) · [Accepted algebraic constructions](../../erdos30/b3_slack/constructions.py)

Set
\[
 A=\max\{2v,\lceil(M+v)/2\rceil\},\qquad W=M-A,\qquad
 l=\max(0,W-v),\quad h=\min(v,W),\quad s=\lfloor(l+h-1)/2\rfloor .
\]
Here \(0<W<2v\) and \(l<h\) eventually in both rows. After a cyclic translation take the representatives \(b\in I_v\) of \(D\). Label \(b\) offers its lower site \(b\) and **all** sites \(u\in[A,M)\) with \(u\equiv A+s-b\pmod v\). Distinct labels have disjoint options.

Every section is Sidon. Two lower sites sum to at most \(2v-2<A\). Mixed sums range from \(A\) to \(M+v-2<2A\). Two upper sites sum to at least \(2A\). In either pure band the residue of a sum recovers the unordered label pair, since \(D\) is cyclic Sidon and both upper labels undergo the same modular reflection. A mixed sum gives an ordered difference \(b-b'\) modulo \(v\) after subtracting \(A+s\). Its two labels differ because the section uses one option per label. Every nonzero directed difference has a unique representation. In each band the labels recover the selected physical sites, including in a double.

Let \(r=(s-b)\bmod v\) in \(I_v\). Labels with \(r<l\) have three choices. Those with \(l\le r<h\) have two. The rest have one. The two-choice labels divide into two intervals of \(r\), namely \([l,s]\) and \([s+1,h)\), whose lengths differ by at most one. Their physical pairs have sums \(H_0=A+s\) and \(H_1=A+s+v\), respectively.

One translation balances all three counts. For any fixed residue set \(Q\) of size \(w\), let \(X(t)=|(D+t)\cap Q|\). Directed difference uniqueness gives
\[
 \sum_t X(t)=kw,\qquad
 \sum_t X(t)^2\le kw+w(w-1).
\]
Each ordered pair of distinct elements of \(Q\) contributes to the second sum at most once. For uniform \(t\) this yields \(\operatorname{Var}(X/k)\le 1/k+|v/k^2-1|=o(1)\). Chebyshev's inequality applied to the three residue sets gives counts \(kw/v+o(k)\) simultaneously on a \(1-o(1)\) fraction of translations, choosing a tolerance tending sufficiently slowly to zero. Discard the one translation wrapping the designated adjacent pair.

Pin the least lower mark and the adjacent pair to their lower sites. Among the remaining labels with upper sites, pin the one with greatest upper site to that site. This costs at most four labels and puts every free option between two fixed sites. Since
\[
 W/v\longrightarrow w_c=\min\{\beta^{-2}-2,\,(\beta^{-2}-1)/2\},
\]
the free binary and ternary counts \(n,n_3\) satisfy \(n/k\to f_2=\min(w_c,2-w_c)\) and \(n_3/k\to f_3=(w_c-1)_+\). In particular \(w_{3/4}=23/18\). Each of the two binary sums occurs \(n/2+o(m)\) times. The exact inequalities
\[
 \beta f_2>13/40,\qquad
 n>(13/40)m,\qquad
 \#\{\text{free binary pairs of sum }H_i\}>(13/80)m\quad(i=0,1)
 \tag{1}
\]
hold for the limiting coefficient and, for the counts, for all sufficiently large \(M\). There are exactly \(2^n3^{n_3}\) sections. Give each free label an independent uniform choice. The resulting law is uniform on the sections.

For a finite example take a full Singer ruler at \(p=23\), so \(k=24\) and \(v=553\). At \(M=1454\) there are seven free binary pairs of sum 1279 and five of sum 1832. At \(M=2048\) there are seven of sum 1674, six of sum 2227, and seven ternary labels, giving \(2^{13}3^7=17{,}915{,}904\) sections. In both examples the section count already exceeds \((25/18)^k\). The simultaneous exclusion of all the old classes in Theorem 1 uses the large-\(M\) estimates that follow. [Exact finite checks](check.py)

## 2. Counting the sections outside the old classes

Condition on **every** ternary choice. The \(n\) binary choices remain independent fair coins, with the same bounds for every conditioning. A containing arithmetic progression has step one because of the adjacent pins. Its span includes the unused option \(x\) in each binary pair. Write \(y\) for the selected partner. Replacing \(y\) by \(x\) preserves Sidonicity, so any representation \(x=u+v'-z\) from the old section uses \(y\). For \(z=y\) there are at most two ordered summand pairs. For \(u=y\) or \(v'=y\) there is at most one representation in each role by uniqueness of the nonzero difference \(x-y\). Thus \(R_S(x)\le4\). The \(n>m/5\) unused options disprove (A2) for every section once \(M^{1/4}>4\). [Definition of (A2) and the unused-option argument](../upper-sih-containers/NOTES.md)

We use the distinct-label count from the single-reflection proof. Suppose a fixed description needs \(k-\rho m\) distinct hits in a template, covered by \(C\) containing an eligible Sidon witness \(P\). Write \(e=|C\setminus P|\). Suppose that erasing \(d=O(1)\) labels from \(P\) leaves at most one eligible option in each of \(b\) free binary pairs. All the other labels together contribute at most \(k-b\) hits. The number of distinct hits is bounded above in distribution by
\[
     k-b+e+d+\operatorname{Bin}(b,1/2).
     \tag{2}
\]
This counts erased or excess labels once even when several sites map to one label. If \(b/2-e-\rho m\) exceeds a positive constant times \(m\), Hoeffding's inequality gives an \(\exp(-\Omega(m))\) upper bound for success. The accepted covers have \(\exp(o(m))\) descriptions at the relevant scales. A successful description with \(k-\rho m\) distinct Sidon labels requires a period or label interval of order \(\Omega(M)\) by counting differences. All the cover errors below are therefore uniform. [Covers and label counts for (A1)–(A6)](../upper-sih-containers/NOTES.md)

For clarity, the changes needed for two physical sums in the old exclusions are listed here. In every row of (2) that uses both colors we take \(b=n\).

| Old class | Bound for two sums | Linear margin used |
|---|---|---|
| (A1), period \(v'\le M\) | Each \(H_i\bmod v'\) selects at most one unordered pair of labels in \(P\), including a double. Erase at most four labels. | \(e<3m/25,\ \rho\le1/100\). |
| (A1), \(M<v'\le2M\) | Physical sites inject into the period. At most two binary pairs lie wholly in \(P\). At most \(e\) more lie wholly in \(C\), since the physical pairs are disjoint. At least \(n-2-e\) independent coins miss \(C\) with probability at least \(1/2\). | \(e<17m/100,\ (n-2-e)/2-\rho m=\Omega(m)\). |
| (A3), (A3∞) | For projected indices \(j,j'\) the equation \(d(j+j')=H_i-2u\bmod v'\) gives at most two integer index sums per color. The order of \(d\) is at least the index length. Erase at most eight labels. | \(e<m/9,\ \rho\le1/100\), including the \(1/135\) row. |
| (A4) | In \(x_0+pj+\epsilon\) with \(p\ge3\), each \(H_i\) fixes the index sum since \(0\le\epsilon+\epsilon'\le2\). Erase at most four labels. | \(e<m/20,\ \rho=1/20\). |
| (A5) | A Freiman map on its whole domain takes all pairs of a given physical sum to a common sum of labels. Erase at most four labels in the Sidon witness, including for group targets with torsion. | \(e<m/500,\ \rho=1/500\). |
| (A6) | For each \(H_i\), at most 28 pairs lie inside single fibres, as their differences are distinct and must be block-start differences. Among pairs crossing two fibres, any two meet a common fibre, since a transversal cannot realize the same sum twice. The two fibres of one such pair contain at most 16 sites. Thus at most 88 binary pairs have both sites anywhere in the system. | At least \(n-88\) coins miss the system with probability at least \(1/2\), and \(\rho\le9/100\). |

Inequality (1) makes every listed margin strict. For the additional cyclic and Erdős–Turán windows, an integer Sidon window parent contains both sites of at most one pair per color. The edit allowance \(4m/25\) is below \((n-2)/2\) by a fixed multiple of \(m\). Proper rank-two box maps use the (A5) argument with \(e<m/400\). For a template translated on three intervals, each \(H_i\) gives at most six label sums and hence at most twelve erased labels per color, with the \(1/135\) interval excess. The respective subexponential counts are unchanged. [Window and box extensions](../upper-sih-windows/NOTES.md) · [Translation on three intervals](../upper-structured-host/NOTES.md)

**The additional single-reflection class.** Fix its \(a,J,H\) and one nonempty member \(C\) of the cover of eligible templates. Select one eligible witness \(P\subseteq C\). The interval cover gives \(e\le(97/2000)\sqrt J\le(97/2000)m\). Choose \(i\) with \(H_i\ne H\) and use only binary pairs of that color. By (1) their number \(b\) exceeds \(13m/80\). If both physical options hit \(P\) on the lower arm, their labels sum to \(H_i-2a\). If both hit on the upper arm, the sum is \(2H-H_i-2a\). Across opposite arms the lower label minus the upper label is \(H_i-H\), which is nonzero. The two sums and one directed difference use at most **six** labels of the Sidon set \(P\). Erasing these suffices in (2), and
\[
 b/2-e-m/100>(13/160-97/2000-1/100)m>m/50 .
\]
The number of choices of \(a,J,H\) is polynomial in \(M\). The interval covers have subexponential size. Hoeffding and the union bound therefore exclude every single-reflection description except on an \(\exp(-\Omega(m))\) fraction. Averaging over the ternary choices proves Theorem 1. [Interval cover](../upper-large-deficit/NOTES.md)

The two finite Singer examples admit an exact classification over every \(H\). Here \(m/100<1\), so success requires every site to hit a distinct template label. The only possible lower coordinate of \(x\) is \(z=\min(x,H-x)\). All \(k=24\) folded coordinates must be distinct, nonnegative, strictly below \(H/2\), and integer Sidon. Their smallest containing interval must have length \(J\le\lfloor(101k/100)^2\rfloor=587\). For each \(1\le H\le2M\), the checker extends one label at a time under these conditions, retaining both choices when they fold to the same \(z\). If \(24\ge(1999/2000)\sqrt J\), the folded ruler itself supplies the template, using its minimum as \(a\). For larger \(J\), try every extra mark below \(H/2\) in \(I_M\) that keeps the span within 587 sites and preserves Sidonicity. This test is exact because 25 marks suffice at every length through 587, and any eligible larger parent contains such a one-mark extension. Take the union of the resulting physical sections over all centers. In the last column a section survives exactly when every fibre is hit, so its probability is the product of the individual fibre hit probabilities.

| \(M\) | All sections | Sections in some single-reflection description | Sections outside every single-reflection description | Probability the host retains a section, per million |
|---:|---:|---:|---:|---:|
| 1454 | 4,096 | 128 | 3,968 | \((16,17)\) |
| 2048 | 17,915,904 | 32,768 | 17,883,136 | \((2064,2065)\) |

Both counts of sections outside the single-reflection class exceed \((25/18)^{24}\). [Finite center enumeration and host products](check.py)

## 3. Product constructions

**Proposition 2.** For each of the three cyclic rulers above, the clipped product
\[
     (D+v\{0,1,2\})\cap I_M
\]
can have seed exponent \(\beta((1-u_c)\log2+u_c\log3)\), where \(u_c=\min(1,\beta^{-2}-2)\). This counts all its \(k\)-point Sidon seeds on the translations below. The exponents are \(0.570162\ldots\) at \(89/100\) and \(0.582627\ldots\) at \(3/4\), both above the SIH ceiling. Every such seed satisfies (A1), and its host exclusion is already proved. [Cyclic-template host theorem](../upper-structured-host/NOTES.md)

Indeed \(M>2v\) eventually. A fraction \(u_c+o(1)\) of the \(k\) marks have a third site, by the translation estimate in §1 applied to the prefix of length \(\min(v,M-2v)\). The other marks have two. Every section is Sidon by reduction modulo \(v\). In any Sidon subset, consecutive selected sites within one fibre give an occurrence of \(v\) or \(2v\) per extra site. Each positive difference occurs at most once, so a \(k\)-point seed can omit at most two labels and still has at least \(k-2\) distinct residues in \(D\). It therefore meets (A1) with room in the edit allowance. To count all seeds, choose their at most two omitted labels and at most two extras, at a polynomial cost. The remaining choices are bounded by the section count. The polynomial factor preserves the exponent.

**Proposition 3.** If both factors grow in a Cartesian product of cyclic rulers \(D_1+v_1D_2\) with \(v_1v_2\le M\) and \(|D_i|\sim\sqrt{v_i}\), that product eventually contains zero seeds in either row. This holds in the full interval and hence in the eight-block host.

Put \(a=|D_1|,\ b=|D_2|\), and view the sites as an \(a\)-by-\(b\) array. Four selected corners of a rectangle give two equal diagonal sums of distinct pairs. For a Sidon selection of \(e\) entries let \(d_i\) count its entries in row \(i\). A pair of columns co-occurs in at most one row. Hence \(\sum_i d_i(d_i-1)\le b(b-1)\). Cauchy–Schwarz gives \(e(e-a)\le ab(b-1)\), so \(e\le a+b\sqrt a=o(ab)\) as both sizes grow. Since \(ab=O(m)\) and \(k/m\to\beta>0\), this rules out every seed.

## 4. A host exclusion and SIH′

Use the following explicit class of fibre systems. Fix \(1\le J\le M\). Use at most \(\max(8,\lfloor M^{1/4}\rfloor)\) maps \(j\mapsto\epsilon j+d\) on integer subintervals of \(I_J\), with \(\epsilon=\pm1\) and \(|d|\le2M\). For each label \(j\), take the set \(F_j\) of its images in \(I_M\). Require distinct labels to have disjoint fibres, and allow empty fibres. For an integer Sidon template \(T\subseteq I_J\), a seed is carried when it hits at least \(k-m/100\) distinct fibres indexed by \(T\). Use either row of the table.

| Maximum \(\lvert F_j\rvert\) | Required \(\lvert T\rvert\) | Maximum \(\sqrt J\) | Upper bound \(U_d\) on mean hit count divided by \(k\) |
|---:|---:|---:|---:|
| 2 | \((1-1/2000)\sqrt J\) or larger | \((101/100)k\) | \(1905264/1953125\) |
| 3 | \((1-1/100000)\sqrt J\) or larger | \((1001/1000)k\) | \(5981237262/6103515625\) |

The first row includes the accepted single-reflection class using its two maps. Every construction of Theorem 1 fits the table with \(J=v\) and \(T=D\) in integer representatives after translation. The lower site is \(j\). For upper sites, restrict each map \(j\mapsto A+s+iv-j\) to the labels for which its image lies in \([A,M)\). Each domain is an interval. Since \(0<W<2v\), there are at most three active upper maps (\(i=0,1,2\)). Together with the lower map they give at most three physical sites per label. The pinned sections still hit all \(k\) labels. The facts \(k/\sqrt v\to1\) and \(\sqrt v/k\to1\) give the tighter density and length conditions for all sufficiently large \(M\).

**Theorem 4.** In both SIH rows the probability that the eight-block host contains a carried seed from any system in the table is \(\exp(-\Omega(m))\) or less. The interval, all maps and the template may be chosen after seeing the host.

In fact the same proof works for any family of \(\exp(o(m))\) geometries fixed before sampling, with disjoint fibres of the stated capacities, regardless of formula for a fibre. For the class just defined there are \(\exp(O(M^{1/4}\log M))=\exp(o(m))\) geometries, as each map is specified by its sign, two endpoints and offset. If a successful template is possible, then \(\binom{\lceil k-m/100\rceil}{2}\le J-1\) by distinct positive differences, so \(J=\Omega(M)\). At the indicated fixed deficit \(\tau\), the interval cover gives \(\exp(o(m))\) containers \(C\) of at most \((1+96\tau)\sqrt J\) labels each. [Interval cover at positive deficit](../upper-large-deficit/NOTES.md)

The host deletes the eight successive blocks with respective probabilities \((55,62,30,53,62,64,28,46)/100\), independently at each site. It hits a fibre of size at most \(d\) with probability at most \(1-(7/25)^d\). The hit indicators for different labels are independent. If the length cap is \(\sqrt J\le h_d k\), the expected number of distinct hit labels in \(C\) is at most \(U_d k\), where
\[
 U_d=(1-(7/25)^d)(1+96\tau)h_d .
\]
The values in the table satisfy \((1-U_d)/2-1/100>1/100000\), including at \(d=3\). Since \(k\ge m/2\), the target \(k-m/100\) exceeds this mean by more than \(m/100000\). Hoeffding applied to \(O(m)\) fibres and the union bound over all the geometries and covers prove the theorem. [Eight-block host](../upper-conditional/NOTES.md) · [Rational margins and finite distributions](check.py)

**SIH′\((c)\).** With the original budgets, edit allowances and quantifiers in (A1)–(A6), including (A3∞), there is a fixed \(r<\beta\log(25/18)\) such that for all sufficiently large even \(M\), all but at most \(\exp(rm)\) seeds satisfy one of those original classes or are carried by a system in either row of the table in this section. The table defines the entire added class in advance of sampling. [Exact original parameters, §1](../upper-conditional/NOTES.md)

**Corollary 5.** SIH′\((c)\) implies \(\ell(N)<c\sqrt N\) for every sufficiently large \(N\), separately for \(c=89/100\) and \(c=3/4\).

The original host theorems exclude (A1)–(A6) with exponentially small failure probability. Theorem 4 gives the same estimate for both added rows. Under SIH′, the union bound for all residual seeds is at most \(\exp(rm)(18/25)^k=\exp(-\Omega(m))\), using the maximum single-site retention \(18/25\). Take \(M=2N\). The accepted fixed-size argument gives \(\Pr(|A_M|=N)\gg M^{-1/2}\), so some host of exactly \(N\) sites has no seed of size \(k=\lceil c\sqrt N\rceil\). This proves the implication. The outstanding step is the residual count in SIH′. The 34 uncertified block partitions at \(3/4\) retain precisely their original status. [Conditional theorem and fixed-size step, §2](../upper-conditional/NOTES.md)

## Reproduction and sources

Theorem 1, Propositions 2–3, Theorem 4 and Corollary 5 are paper results. The checker verifies the numerical inequalities with rational arithmetic. It reuses the accepted finite-field constructors and eight-block probabilities. Run from the repository root with Python 3 and NumPy.

~~~sh
python3 -IB experiments/erdos530/upper-sih-prime/check.py
python3 -IB experiments/erdos530/upper-sih-containers/check.py
python3 -IB experiments/erdos530/upper-conditional/margins.py
scripts/check.sh
~~~

For each of 24 finite rulers the new checker enumerates pairs of sites, including doubles. For every two different representations of a sum it checks that some label would have to choose two sites, certifying all 23,248,406 sections in those families. It also directly enumerates smaller families and the \(M=1454\) Singer example, counts unused-site representations, tests all three orientations in the one-center erasure argument, and compares the host hit polynomial with enumeration of retained subsets. The product checks include rectangular and rectangle-free selections. [Checker](check.py)

Phal and Gemini describe the union-bound cost of sampling subsets of a single ruler and the fingerprint method for interval hosts. Bailleul and Riblet supply the Singer covering used here, and Park uses the Ruzsa ruler. On the universal lower-bound side, the October 2026 sidon-palomar report is the earliest \(2/(3\sqrt3)\) proof in the supplied archive, followed by Park's independent proof. The literature check was limited to the offline sources. [Phal–Gemini, §1.2](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet, §2.1](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
