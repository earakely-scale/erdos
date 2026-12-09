# Reflected Sidon sets disprove both rows of the Sidon inverse hypothesis

The Sidon inverse hypothesis SIH fails at \(c=89/100\) and at \(c=3/4\). In both rows, one explicit container of \(O(\sqrt M)\) sites has exponentially more exceptional seeds than SIH permits. Its two choices for a label \(b\) are \(b\) and \(H-b\). Their common sum obstructs the template and block classifications. The eight-block random host excludes this whole construction, even with edits and with the parent chosen after sampling. Both theorems have paper proofs. The accompanying checker verifies rational margins and finite instances. [Definition of SIH and its conditional implication, §§1–2](../upper-conditional/NOTES.md)

## 1. The counterexample

Write \(I_M=\{0,\ldots,M-1\}\), \(m=\sqrt M\), \(\beta=c/\sqrt2\), and \(k=\lceil\beta m\rceil\). A seed is an integer Sidon \(k\)-subset of \(I_M\), with doubles included in the unordered pair sums. Fix any allowed common-step progression budget \(B_M\log M=o(m)\) in (A5) and any prescribed list \(\mathcal F_M\) of \(\exp(o(m))\) transversal-Sidon block systems in (A6). A seed is *exceptional* if it is outside (A1), (A2), both capped (A3) rows, (A3∞), (A4), (A5), and every member of this list with the stated edit allowance. The list may depend on \(M\) and on the construction.

**Theorem 1.** For each of the two values of \(c\), for every sufficiently large even \(M\), the number of exceptional seeds is at least
\[
 \exp\bigl((\nu\log 2-o(1))m\bigr),\qquad
 \nu=\beta\min\{1,\beta^{-2}-2\}.
\]
These seeds are sections of one family of \(k\) disjoint singletons and pairs, fixed independently of the progression budget and block list. The exponent exceeds SIH's ceiling \(\beta\log(25/18)\). Indeed \(\nu/\beta=4158/7921>1/2\) at \(89/100\) and \(\nu/\beta=1\) at \(3/4\), while \(2\cdot18^2>25^2\).

| \(c\) | Exceptional-seed exponent \(\nu\log 2\), rounded | SIH ceiling \(\beta\log(25/18)\), rounded |
|---|---:|---:|
| \(89/100\) | 0.228984 | 0.206736 |
| \(3/4\) | 0.367597 | 0.174216 |

### Constructing the container

Let \(q\) be the least prime at least \(k\). The prime number theorem gives \(q/k\to1\). A cyclic Singer set has \(q+1\) marks modulo \(L=q^2+q+1\). Its \(q(q+1)=L-1\) nonzero ordered differences are distinct, so two marks have directed difference 1. Choose \(k\) marks including these two. Their representatives after any cyclic translation form an integer Sidon ruler \(D\subset I_L\), and \(L/M\to\beta^2\). [Singer's lemma in Bailleul–Riblet, §2.1](https://arxiv.org/abs/2605.03181)

Set \(H=3L-1\). Each \(b\in D\) offers its lower site \(b\), and offers \(H-b\) when this site belongs to \(I_M\). The upper sites lie in \([2L,3L-1]\). The possible sums of two lower sites, a lower and an upper site, or two upper sites lie respectively in
\[
 [0,2L-2],\qquad [2L,4L-2],\qquad [4L,6L-2].
\]
The first and last bands recover the unordered pair of labels by Sidonicity of \(D\). A mixed sum \(H+b-b'\) recovers the ordered pair by uniqueness of the nonzero difference in \(D\). The difference is nonzero because a section chooses only one site of each label. Thus every section is Sidon.

The labels admitting both sites form the marks in the final \(w=\min(L,\max(0,M-2L))\) positions of \(I_L\). Averaging the \(L\) cyclic translations gives \(kw/L\) such marks. Only one translation wraps the designated adjacent pair at \(L-1,0\). Moving an optimal translation by one changes the suffix count by at most one, so choose a nonwrapping translation with at least \(kw/L-1\) paired marks. Pin the adjacent pair and the least mark to their lower sites. Pin the least remaining paired mark to its upper site. There are enough paired marks for these choices for large \(M\). Call the remaining pairs free and their number \(n\). Their sites are disjoint, and
\[
 n\ge kw/L-5\ge(\nu-o(1))m,\qquad n\le k .
\]
In particular \(n>8m/25\) eventually in both rows, as follows by squaring the displayed formula for \(\nu\). The container has exactly \(k+n\) sites. It contains one site for each fixed label and both sites for each free label. Give the \(n\) choices independent fair coins. They produce exactly \(2^n\) different seeds.

### Every section fails (A2)

A containing integer progression contains the pinned adjacent sites, so it has step one. Its span contains both options of every free pair by the two extremal pins. Let \(x\) be the unused option and \(y\) its chosen partner. Replacing \(y\) by \(x\) gives another Sidon section. Every representation \(x=s+t-z\) from the old section uses \(y\), since otherwise \(s+t=x+z\) would be a nontrivial equality in the new section. At \(z=y\) there are at most two ordered summand pairs. At \(s=y\) or \(t=y\) the nonzero difference \(x-y\) gives at most one representation in each role. Hence \(R_S(x)\le4<M^{1/4}\) eventually. Each containing progression has at least \(n>m/5\) such sites outside \(S\). [Unused-option argument for translated lifts, Theorem A](../upper-structured-stability/NOTES.md)

**Finite example.** At \(c=89/100,\ M=1334,\ k=q=23\), fix the sites \(36,45,85,172,220,224,244,251,325,326,1330\). For each
\[
 b\in\{342,367,389,418,456,474,486,518,529,539,544,552\}
\]
choose \(b\) or \(1658-b\). All 4,096 sections are Sidon and fail (A2), since \(4^4<1334<(5\cdot12)^2\). Their count already satisfies \(2^{12}18^{23}>25^{23}\). The simultaneous exclusions for the other classes use the asymptotic estimates below.

### Counting distinct label hits

For a fixed description, let \(C\) be a container of labels, \(P\subseteq C\) a fixed certifying Sidon set, and \(e=|C\setminus P|\). A site in the domain of the description has one label. Suppose one can erase at most \(d=O(1)\) labels from \(P\) so that at most one site of each free pair maps into what remains. The number of **distinct** labels of \(C\) hit by the section is at most
\[
 k-n+d+e+X,\qquad X\ \text{stochastically dominated by }\operatorname{Bin}(n,1/2).
 \tag{1}
\]
The fixed choices contribute at most \(k-n\) labels, the erased and excess labels contribute at most \(d+e\), and each free coin has probability at most \(1/2\) of hitting the remaining labels. Thus if \(n/2-e-\rho m\ge\gamma m\) for some fixed \(\gamma>0\), the probability of at least \(k-\rho m\) hits is \(\exp(-\Omega(m))\) by Hoeffding's inequality, using \(n\le k=O(m)\). A union over \(\exp(o(m))\) fixed descriptions preserves exponential decay.

In the template cases below a successful description needs at least \(k-\rho m\) distinct labels in the template. Nonzero ordered differences in a finite group, or positive differences in an interval, then force the group order or interval length to be \(\Omega(M)\). Hence the large-parameter cover estimates apply uniformly. In an interval cover discard empty cases and choose one eligible Sidon subset per used container before tossing the coins.

**Cyclic templates (A1).** Use the weaker density \(a=19/20\) and larger allowance \(\rho=1/100\) for both rows. At each \(v\le2M\) the cyclic cover gives \(\exp(O(v^{7/16}\log v))\) containers, each with
\[
 e\le(b+o(1))\sqrt v,\qquad b=a(1-a^2)/(2a^2-1)=741/6440.
\]
Whenever both residues of a free pair belong to \(P\), they sum to \(H\bmod v\). Since \(P\) is Sidon, all such pairs use at most two labels, including the possibility of a double. For \(v\le M\) use (1) with \(d=2\) and \(e<3m/25\) eventually. This leaves \(n/2-e-\rho m>(4/25-3/25-1/100)m\).

For \(M<v\le2M\) all physical sites have distinct residues. At most one free pair has both options in \(P\). Each further pair with both options in \(C\) uses its own excess residue, so at least \(n-1-e\) pairs each miss \(C\) with probability at least \(1/2\), independently. Here \(e<17m/100\) eventually because \(b\sqrt2<17/100\). Half of \(n-1-e\) exceeds \(m/100\) by a fixed multiple of \(m\). The binomial lower tail and the union over all containers and periods exclude (A1) except for an \(\exp(-\Omega(m))\) fraction. [Cyclic cover, Theorem 1](../upper-structured-host/NOTES.md)

**Projected progressions (A3) and (A3∞).** Write \(J\) for the index interval length and \(\phi(i)=u+di\bmod v\) for the injection on \(I_J\). If both sites have indices \(i,j\in P\), then \(d(i+j)\equiv H-2u\bmod v\). The order of \(d\) modulo \(v\) is at least \(J\) by injectivity. Thus there are at most two possible integer sums in \([0,2J-2]\), and Sidonicity of \(P\) leaves at most four labels to erase in (1). This also covers nonunit steps.

At deficits \(\tau=1/2000\) and \(10^{-5}\), the interval cover gives \(e\le97\tau\sqrt J\). At \(\tau=1/135\), the sharper cover has size at most \((115/108)\sqrt J\), so \(e\le(115/108-134/135)\sqrt J=(13/180)\sqrt J\). Since \(J\le v\le2M\), all three bounds give \(e<m/9\). Use (1) with the largest allowance \(m/100\). The geometry parameters \(J,v,u,d\) give only polynomially many choices in addition to the subexponential covers. The argument works throughout the two stated width caps and the uncapped row. [Capped rows, §1](../upper-structured-stability2/NOTES.md) · [Interval cover, Theorem 1](../upper-new-cover/NOTES.md) · [Uncapped row and interval excess](../upper-fibre-uncapped/NOTES.md)

**Digits (A4).** In a fixed system the options over index \(i\) have the form \(x_0+pi+\epsilon\) with \(p\ge3\) and \(\epsilon\in\{0,1\}\). If both reflected sites hit indices in \(P\), then \(H-2x_0=p(i+j)+\epsilon+\epsilon'\) determines \(i+j\) uniquely. Erasing the at most two labels in that unordered pair suffices. For the digit row \(e\le(97/2000)\sqrt J<m/20\) since \(J\le M\). Its \(m/20\) edit allowance therefore fits in (1). The geometric parameters for systems with enough labels have polynomially many choices. [Digit parameters and cover, Theorem F](../upper-structured-stability2/NOTES.md)

**Freiman pullbacks (A5).** Fix a permissible domain \(U\) and a Freiman map \(\psi\) to an abelian group. For all free pairs with both sites in \(U\), the group sum \(\psi(b)+\psi(H-b)\) is the same by the Freiman property. When both labels are in \(P\), Sidonicity again leaves at most two labels to erase. This argument allows arbitrarily many sites per label and torsion in the group.

The finite-group cover at density \(a'=1999/2000\) gives \(e\le(b'+o(1))\sqrt v\), where \(b'=a'(1-a'^2)/(2a'^2-1)=7994001/7984004000\). The integer-template cover gives \(e\le(97/100000)\sqrt v\). In both cases \(v\le2M\) gives \(e<m/500\) eventually. Apply (1) with \(\rho=1/500\). The map and container enumeration in Theorem 2b counts \(\exp(o(m))\) descriptions for the given budget. It includes all finite abelian groups at these orders and all integer maps after trimming each progression to the preimage of the template interval. The same enumeration applies to our fair choices since the descriptions are fixed independently of those choices. [Domain and map enumeration and label excess, Theorem 2b](../upper-fibre-dichotomy/NOTES.md)

**Prescribed block systems (A6).** Fix a listed system. A fibre has at most eight sites in a common column, with offsets among the eight block starts \(t_i=\lceil iM/8\rceil\). If both reflected sites land in the same fibre, their positive difference \(H-2b\) is one of at most \(\binom82=28\) differences \(t_j-t_i\) for \(i<j\). These differences \(H-2b\) are distinct across source labels, so at most 28 free pairs have this property.

Among free pairs whose sites land in two distinct fibres, choose one such pair if any exist. Every other such pair uses one of its two fibres. Otherwise the four sites could be selected in a single transversal, giving two different unordered pairs of sum \(H\). The two fibres together have at most 16 sites, and the source pairs are disjoint. Hence at most \(28+16\) free pairs have both sites anywhere in the system. Among the others the number of chosen sites outside the system stochastically dominates \(\operatorname{Bin}(n-44,1/2)\) for large \(M\). Each outside site costs one edit. The binomial mean exceeds the larger allowance \(9m/100\) by a fixed multiple of \(m\). Apply Hoeffding and sum over the prescribed \(\exp(o(m))\) systems. The argument covers every partition and the clipped last column. [Transversal-Sidon systems and rounded columns, §3](../upper-fibre-dichotomy/NOTES.md)

Combining the estimates leaves at least \(2^n(1-\exp(-\Omega(m)))\) exceptional seeds, proving Theorem 1. In particular any cover of all seeds by \(\exp(o(m))\) containers has some member containing at least \(\exp((\nu\log2-o(1))m)\) exceptional seeds, by pigeonhole. This applies to the existing outer cover for every fixed positive target density. [Outer cover, Theorem 2](../upper-slope/NOTES.md)

**Corollary.** The same lower count survives the proposed extensions by cyclic windows, Erdős–Turán windows and Freiman maps on proper rank-two progressions. It also survives the earlier alternative of a template translated separately on three intervals. [Window and box extensions, Theorems 1 and 3](../upper-sih-windows/NOTES.md) · [Three-interval alternative, Theorem 3(3)](../upper-structured-host/NOTES.md)

**Proof.** Each window parent \(W\) in the extension is itself integer Sidon. For a cyclic window the period is greater than \(2M\), so reduction is injective on \(I_M\). For an Erdős–Turán window, clipping a translated, signed dilate preserves the Sidon property. At most one free pair lies entirely in \(W\), by the common sum \(H\). The number of chosen sites outside \(W\) dominates \(\operatorname{Bin}(n-1,1/2)\). Since \(\nu/2>4/25\) strictly in both rows, falling within the extension's \(4m/25\) edits costs \(\exp(-\Omega(m))\) per parent. For every prescribed deficit sequence \(\eta_M\to0\), the accepted near-maximal cyclic template count gives \(\exp(o(m))\) parents in the stated period range. Only polynomially many Erdős–Turán windows have the required cardinality. [Near-maximal template count, Lemma 7](../upper-hosts/NOTES.md) · [Window parameters and count, §1](../upper-sih-windows/NOTES.md)

For the box maps, the common-sum proof of (A5) still erases at most two labels. The accepted enumeration on proper boxes is subexponential, now with \(v\le4M\). Its excess is at most \((2\max\{b',97/100000\}+o(1))m<m/400\). Apply (1) with \(m/500\) edits. For the three translated intervals, the label of a site \(x\) has the form \(x-t_i\) for one of three translations \(t_i\). Two reflected sites prescribe one of at most six integer sums \(H-t_i-t_j\) in \(P\), so one can erase at most twelve labels. Use the same \(1/135\) interval cover and (1). The cap \(\sqrt J\le(501/500)k\) gives \(J\le2M\) eventually, and there are only polynomially many choices of cuts and translations. [Box enumeration, §3](../upper-sih-windows/NOTES.md) · [Translation systems and width cap](../upper-structured-host/NOTES.md)

## 2. Excluding the reflected family in the random host

**Theorem 2.** In either row, with probability \(1-\exp(-\Omega(m))\), the eight-block host contains no \(k\)-point set hitting at least \(k-m/100\) distinct labels in any of the following systems. Take a base interval \(a+I_J\subseteq I_M\), with \(\sqrt J\le(101/100)k\), and an integer \(H\) with \(2(a+J-1)<H\le2M\). For each label \(j\) in an integer Sidon template \(T\subseteq I_J\) of size at least \((1999/2000)\sqrt J\), the sites are
\[
 F_j=\{a+j,\ H-a-j\}\cap I_M .
\]
The interval, reflection and template can all be chosen after the host is observed.

**Proof.** The fibres over all indices in \(I_J\) are disjoint. Each has at most two sites, and each site is deleted independently with probability at least \(7/25\). The probability of hitting a fibre is therefore at most \(p_2=1-(7/25)^2=576/625\). A template large enough to give the required hits forces \(J=\Omega(M)\) by distinct positive differences. At \(\tau=1/2000\) the integer interval cover has \(\exp(o(m))\) members \(C\), each of size at most \((1+96/2000)\sqrt J\). The expected number of its hit labels is at most
\[
 p_2(1+96/2000)(101/100)k < (122/125)k .
\]
Since \(k>m/2\), this is more than \(m/500\) below \(k-m/100\). The hit indicators are independent across labels, and \(|C|=O(m)\). Hoeffding and a union bound over the covers and the \(O(M^3)\) geometric parameters prove the claim. [Interval cover at small fixed deficit](../upper-large-deficit/NOTES.md) · [Eight-block deletion law](../upper-structured-host/NOTES.md)

The construction in §1 takes \(a=0,\ J=L,\ H=3L-1,\ T=D\). It hits all \(k\) labels, and \(k/\sqrt L\to1\) gives the density and length hypotheses. Theorem 2 therefore supplies a class that can be added to the host exclusion in the conditional argument. Conditioning on exactly \(M/2\) retained sites costs only a polynomial factor by the accepted fixed-size argument. Coverage of the remaining seeds after adding this class, and the unrestricted \(0.89\) and \(0.75\) bounds for \(\ell(N)/\sqrt N\), remain open here. [Conditional reduction, Theorem 1](../upper-conditional/NOTES.md)

## Reproduction and sources

From the repository root run

~~~sh
python3 -IB experiments/erdos530/upper-sih-containers/check.py
scripts/check.sh
~~~

The checker reuses the accepted Singer constructor, host probabilities and partition enumerator. It checks every one of 13,080 sections in seven finite examples, with 162,136 unused-site representation counts. It tests cyclic hit-count tails, nonunit projected steps, digit labels and a Freiman map into \(\mathbb Z/4\times\mathbb Z/2\) with repeated fibres. Across 8,280 block placements it finds 316 systems with all transversals Sidon and checks their common-sum restrictions. Direct enumeration gives the full host hit-count distribution in 126 examples, including 21 with partially clipped reflections.

The construction uses Singer's ruler and the accepted covers cited above. Phal and Gemini discuss the counting cost of subsampling one Sidon set and the role of fingerprints. On the lower-bound side, the October 2026 sidon-palomar report contains the earliest proof of \(2/(3\sqrt3)\) in the local archive, followed by Park's independent proof. The literature check was limited to the supplied offline sources. [Phal–Gemini, §1.2](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
