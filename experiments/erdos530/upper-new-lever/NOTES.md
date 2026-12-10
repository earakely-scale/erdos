# A new lever for the terminal step of Erdős #530 (t-9360b38449)

Status (2026-12-10, cc-slate-heron): all three levers assessed. **None of them beats \(c=\sqrt{1-1/s}\approx0.92950\) with the current certificates, so no new limit is claimed.** Each negative comes with the reason and, where one exists, the exact target a future certificate must reach. One finding constrains every lever: as long as the counting cap \(x\le0.8427\) for pairs with \(t\ge1\) stays, no lever goes below \(\sqrt{0.8427}=0.918\) (Proposition A3). Reaching \(0.9\) also needs \(x\le0.81\) at \(t\ge1\).

## Summary

| lever | result | kind | what would pay |
|---|---|---|---|
| (a) convex constraint \(f(x,t)\le0\) instead of the line | The deletion step sees the proved region only through one supporting line in direction \((1,\delta)\) (Legendre transform). With the corner, the line point at \(t=4/5\) and the counting cap, the value is exactly \(1-1/s\). The per-radius kernel bounds are flat (\(\beta\cdot10^4=2721\)–\(2729\)) and gain \(<3\cdot10^{-5}\) in \(c\). | Prop. A1, A3 paper; A2 paper + exact check; profile by computation | slope \(\le4\) from \(t=0.3\) on gives \(0.899\). A better slope counts only where it starts below \(t_{\rm crit}=1/(2(1-1/s))\approx0.579\), i.e. at radii \(R\le1.73\), and only with the cap \(x\le c^2\) at \(t\ge1\) (A3: the present cap alone holds every lever at \(c\ge0.918\)) |
| (b) other hosts | Every host of density \(\bar q\) in its hull has coefficient \(\ge\sqrt{\bar q}\) (B0). Position-dependent or correlated hosts of positive density give the same program as the uniform host at \(\bar q\) (B1, B2), so their value is again \(\ge1-1/s\). | paper (B2's \(\delta'>1/s\) branch by float grid) | a different method (vanishing density, or terminal limits that record positions) |
| (c) seed–terminal correlation, second moment | Concentration (C1) shows only the exact mean \(\mathbb E\,\alpha(G_q)\) can be gained, so higher moments add nothing. The per-outsider charge \(\varphi\le1\) is attained by matchings, which occur as terminal graphs (C0). Nothing proved about terminal graphs bounds \(\varphi\) below 1 (C3). | C1 paper; C2 exact check; C3 paper | a structural theorem making outsiders of retained pairs share \(\ge2\) seed neighbours, plus the cap \(x\le0.81\) at \(t\ge1\). Shared seeds give \(\varphi=1/(1+q)\approx0.54\), and \(0.9\) then needs \(\le36.5\%\) of outsiders matched, the rest on long shared paths (tables in §(c)) |

Notation follows [upper-slope-floor](../upper-slope-floor/NOTES.md) §1 and [upper-slope](../upper-slope/NOTES.md) §§4–5: \(\mathcal T\) is the set of terminal limits \((x,t)\), \(s=2880000/391819\) is the slope of upper-slope-floor §2.1, retention is \(q=1-\delta\), the target has \(\kappa m\) points with \(m=\sqrt M\), and the host has \(N=qM\) points, so the coefficient is \(c=\kappa/\sqrt q\).

Claims are labelled *paper proof*, *exact check* (Python Fractions) or *exploration* (floats).

## Lever (a): the deletion step sees only one supporting line of \(\mathcal T\)

**Proposition A1 (paper proof).** Fix \(0<\delta<1\) and \(\kappa\). The graph moment lemma ([upper-threshold §5, Lemma 2](../upper-threshold/NOTES.md)) makes a retained pair with limit \((x,t)\) exponentially unlikely to keep \(\kappa m\) target points if and only if
\[
 \kappa>q\,(x+\delta t),\qquad q=1-\delta .
\]
*Proof.* Put \(\varphi(u)=(x-t)\log A_{e^u}+t\log B_{e^u}\) with \(A_y=\delta+qy\) and \(B_y=\delta^2+(1-\delta^2)y\). The lemma gives \(\tfrac1m\log\mathbb E\,e^{uX}\le\varphi(u)+o(1)\). \(\varphi\) is convex with \(\varphi(0)=0\) and \(\varphi'(0)=(x-t)q+t(1-\delta^2)=q(x+\delta t)\). So \(\inf_{u>0}(\varphi(u)-\kappa u)<0\) iff \(\kappa>\varphi'(0)\). Conversely, when \(x\ge t\), a graph made of \((x-t)m\) isolated vertices and \(tm\) disjoint edges has these \((\alpha,|U|)\) and attains the lemma; its surviving independence number concentrates at \(q(x+\delta t)m\). So an argument that sees a terminal graph only through \((\alpha,|U|)\) cannot do better. \(\square\)

So the deletion step needs, for some \(\delta\) and \(\kappa\),
\[
 (1-\delta)\,h_\delta(\kappa)<\kappa,\qquad h_\delta(\kappa)=\sup\{x+\delta t:(x,t)\in\mathcal T',\ x\ge\kappa\},
\]
where \(\mathcal T'\supseteq\mathcal T\) is whatever region has been proved, and it gives \(c^2=\kappa^2/(1-\delta)\). \(h_\delta\) is the support function of \(\mathcal T'\cap\{x\ge\kappa\}\) in the direction \((1,\delta)\). So only the convex hull of the proved region matters, and only through one supporting line, whose direction is tied to the retention. If \(\mathcal T'=\{x\le1-G(t)\}\), then \(h_\delta=1+\sup_t(\delta t-G(t))\), the Legendre transform of \(G\) (restricted to \(1-G(t)\ge\kappa\)). It depends only on the lower convex envelope of \(G\). A convex constraint \(f(x,t)\le0\) is therefore worth exactly its supporting lines, and the best one is chosen by optimizing \(\delta\).

The corner \((1,0)\) is a terminal limit (a Singer set as container and target, upper-slope-floor §4). It forces \(h_\delta\ge1\), so \(c^2>1-\delta\). To beat \(\sqrt{1-1/s}\), the method needs \(\delta>1/s\). For \(\delta\) just above \(1/s\), a boundary point \((1-t_0/s,t_0)\) raises \(h_\delta\) to \(1+(\delta-1/s)t_0\). The cubic \(f(\delta)=(1-\delta)(1+(\delta-1/s)t_0)^2\) increases at \(\delta=1/s\) exactly when
\[
 2t_0(1-1/s)>1,\qquad\text{i.e. } t_0>t_{\rm crit}=\frac{1}{2(1-1/s)}\approx0.5787 .
\]
**Boundary points with \(t<t_{\rm crit}\) are cheap and points with \(t>t_{\rm crit}\) are expensive.** A slope bound matters at full strength only where \(t\ge t_{\rm crit}\).

**Proposition A2 (paper proof + exact check).** Suppose \(\mathcal T'\) contains the corner \((1,0)\), the boundary point \((1-\tfrac45\cdot\tfrac1s,\tfrac45)\), and the points \((842/1000,\,t)\) for every \(t\ge1\). Then the deletion program has value exactly \(c^2=1-1/s\). The conclusion of upper-slope-floor §2.1 is such a region: (TS) at \(s\) allows the boundary point, and the counting test \(T(x,1)\le2+\xi^2\) of upper-slope2 (2) allows \(x=842/1000\) at \(b=1\), as does the kernel inequality at every \(b\le4/5\). **So lever (a) gains nothing from the current certificates.**

*Proof.* Let \(\delta_3=1-k_1^2/(1-1/s)\) with \(k_1=842/1000\), and \(\delta^*=(2t_0-1+t_0/s)/(3t_0)\) with \(t_0=4/5\). If \(\kappa\le k_1\), then \(h_\delta(\kappa)=\infty\) for \(\delta>0\), so \(\kappa>k_1\) always. Case \(\delta\le1/s\): \(\kappa>(1-\delta)h\ge1-\delta\), so \(c^2>1-\delta\ge1-1/s\). Case \(\delta\ge\delta_3\): \(c^2>k_1^2/(1-\delta)\ge1-1/s\). Case \(1/s<\delta<\delta_3\): if \(\kappa>x_0=1-t_0/s\), then \(c^2>x_0^2/(1-1/s)\ge1-1/s\), since \(x_0\ge1-1/s\). Otherwise the boundary point is in range, so \(c^2>f(\delta)\ge f(1/s)=1-1/s\), because \(f\) increases on \([1/s,\delta^*]\ni\delta\). [lever_a.py](lever_a.py) checks \(T(k_1,1)<2+\xi^2\), \(1/s<\delta_3<\delta^*\) and \(x_0\ge1-1/s\) in Fractions: \(1/s=0.136048<\delta_3=0.179394<\delta^*=0.295349\). The value \(1-1/s\) is reached as \(\delta\downarrow1/s\), \(\kappa\downarrow q\). \(\square\)

**Proposition A3 (paper proof): the cap floor.** Every lever that keeps the corner \((1,0)\) and the counting cap (points \((k_1,t)\) for all \(t\ge1\)) has value \(c^2>k_1\), whatever it does elsewhere, so \(c>\sqrt{842/1000}=0.91761\) (and \(c\ge0.91800\) with the exact counting root \(0.842724\)). *Proof.* As in A2, \(\kappa>k_1\) and \(\kappa>(1-\delta)\cdot1\), so \(c^2=\kappa^2/(1-\delta)>\max\big(k_1^2/(1-\delta),\,1-\delta\big)\ge k_1\). \(\square\) The cap points sit at \(t\ge1\), the radius \(R=b=1\). **Any route to \(c=0.9\) must therefore also prove \(x\le0.81\) for pairs with \(t\ge1\)**, i.e. \(2(1-x)\ge0.38\) at \(b=1\), against \(0.3146\) from counting and \(\beta\approx0.272\) from the kernel now. A3 assumes that cap pairs with arbitrarily large \(t\) are allowed, as A2 and the float program do. The outer container actually gives \(x+t<4\). With that bound, a charge \(\delta\varphi t\) on the cap pairs (lever (c) below) escapes A3 at \(c=0.9\) and \(\delta=0.19\) (the smallest \(\delta\) the corner allows at \(c=0.9\), since \(c^2>1-\delta\)) only if \(0.842+0.19\cdot3.158\,\varphi<1\), i.e. \(\varphi<0.26\) on pairs with \(t\ge1\). At larger \(\delta\) the cap condition \(0.9/\sqrt{1-\delta}>0.842+3.158\,\delta\varphi\) gives \(\varphi<0.25\) at \(\delta=0.3\), and the line points with \(t\le4/5\) then bind as well.

**Using every radius separately (exploration).** The proof of §2.1 gives one linear inequality \(2(1-x)\ge b(\beta-(R-1/b)^2/R)\) per \(b\le4/5\), and (TS) is their envelope with the worst rounding. Could the per-radius inequalities form a curved region with a better supporting line? [beta_profile.py](beta_profile.py) bisects, at sample lengths, the largest gain \(\beta\) at which slope3's shipped integer dual passes every reflected center ([beta_profile.log](beta_profile.log)):

| \(n\) | 300 | 320 | 360 | 400 | 480 | 600 | 768 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(b=240/n\) | .800 | .750 | .667 | .600 | .500 | .400 | .3125 |
| largest passing \(\beta\cdot10^4\) | 2721 | 2726 | 2729 | 2727 | 2726 | 2725 | 2724 |

(For \(n>768\) the probe omits the capped-center cut checks, so its larger values there, about 0.31, are not certificates.) The profile is flat to within \(0.3\%\). The binding point is \(b=4/5\), where \(t_0=4/5>t_{\rm crit}\). Proposition A2 with slope \(2\cdot10^4/2722\), just beyond the n = 300 dual's failure, still gives \(c\ge0.92946221\) (second run in [lever_a.log](lever_a.log)). So with this kernel and dual, lever (a) is worth less than \(3\cdot10^{-5}\) in \(c\). A float solve of the full program on the envelope of the per-radius bounds plus the counting curve on \([4/5,1]\) returns \(c=0.929501\) at \(\delta=0.1361\), the line value up to grid error.

**Where lever (a) would pay (exploration).** The Legendre form says what a better certificate must deliver. Keep slope \(s=7.35\) on \([0,t_1]\) and suppose a slope \(s_{\rm hi}\) were proved on \([t_1,1]\) (and so the cap \(x\le1-G(1)\) for \(t\ge1\)). Float solve of the program ([lever_a.log](lever_a.log), Part 2):

| \(t_1\) \ \(s_{\rm hi}\) | 6 | 5 | 4 | 3 |
|---:|---:|---:|---:|---:|
| 0.30 | .92183 | .91309 | .89917 | .87395 |
| 0.45 | .92546 | .92164 | .91424 | .89972 |
| 0.579 | .92906 | .92827 | .92584 | .91946 |
| 0.70 | .92950 | .92950 | .92950 | .92950 |
| full line at \(s_{\rm hi}\) | .91287 | .89443 | .86603 | .81650 |

A better slope helps only where it starts below \(t_{\rm crit}\approx0.58\), that is, at radii \(R=1/b\ge1/0.58\approx1.73\) and below. A slope-7.35 stretch near the corner costs much less than a full slope-7.35 line: slope 4 from \(t=0.3\) on gives \(0.899\). That row also lowers the cap to \(1-0.3/s-0.7/4=0.784\), below \(0.81\), as A3 requires. So, for the kernel route, the useful target is not a uniform gain but a larger gain for \(b\in[0.3,1]\) (radii \(R\le3.3\)). The kernel \(W\) in Lemma 3 of upper-slope may depend on \(R\), because (5)–(6) are applied one radius at a time, so a kernel tuned to short radii is allowed. Whether per-radius kernels raise \(\beta\) at \(R\in[1.25,1.73]\) is untested.

## Lever (b): other hosts

**Fact B0 (paper proof; standard averaging).** Every host \(H\subseteq[M]\) with \(|H|=N=\bar qM\) has a Sidon subset of size at least \((1-o(1))\bar q\sqrt M\), so its coefficient is at least \(\sqrt{\bar q}\). *Proof.* Take the least prime \(r\ge\sqrt M\) and a Singer set \(\Sigma\) of \(r+1\) residues modulo \(v=r^2+r+1\), so \(v\ge M\) and \(v=(1+o(1))M\). Since \(v\ge M\), each residue has at most one representative in \([1,M]\), so the representatives of a translate \(\Sigma+j\) form a Sidon set, and \(\mathbb E_j|H\cap(\Sigma+j)|=N(r+1)/v=(1+o(1))N/\sqrt M\). \(\square\) For the uniform random host at \(q=1-1/s\) the method's upper bound \(\sqrt q\) therefore meets this floor: its Sidon coefficient is exactly \(\sqrt q+o(1)\). The obstacle at smaller \(q\) is the proof, not the host, at least while the lift floor of [upper-hosts](../upper-hosts/NOTES.md) §2 stays at \(\sqrt q\) (lifts with two representatives beat one only when \(1+\delta>\sqrt2\), i.e. \(q<0.586\)). So for \(c=0.9\) a host must have density at most \(0.81\) in its interval hull, whatever its law. This is the corner \((1,0)\) of lever (a), and it is a true property of the host, not of the method. Note that \(\sqrt{1-1/s}\) at \(s=5.26\) is \(0.9\). A different host can only help by lowering the **outsider** charge.

**Proposition B1 (paper proof, first order).** Let retention depend on position, \(q(y)\) with mean \(\bar q\), independently over sites. Suppose the method knows a terminal pair only through \((x,t)\), as now. A matched outsider \(u\) with seed partner \(a\) adds \(\delta(y_a)q(y_u)\) to the expected survivors, against \(\bar q\bar\delta\) for the uniform host. An argument that sees a terminal pair only through \((x,t)\) must allow every pairing of outsider positions with seeds. Choose the \(tm\) partners among seeds where \(\delta\) is largest and the outsiders where \(q\) is largest. Then the charge is at least \(\bar\delta_{\rm top}\,q_{\max}\,t\ge\bar\delta\bar q\,t\), with equality only for constant \(q\). The seed part is at least \(\bar q x\) for equidistributed seeds, which is forced as \(x\to1\). So every position-dependent profile faces at least the uniform program at \(\bar q\), and **position-dependent deletion cannot beat \(\sqrt{1-1/s}\)** unless the terminal limit records positions of outsiders and partners. The same argument applies to correlated hosts (two-scale labels, unions of dilates) whenever a positive density of site pairs is asymptotically independent: the pairing can use those pairs. A correlated host helps only if the outsider–partner pairs of every terminal graph are forced into positively correlated positions, which needs geometric information that (P1)–(P3) do not record.

**Proposition B2 (paper proof for \(\delta'\le1/s\); float check otherwise).** Let the host law be arbitrary, with \(|H|=(\bar q+o(1))M\) with high probability (correlations allowed: two-scale labels, unions of dilates, sieves). Averaging over Singer translates gives a seed \(S\) whose survival rate is \(q'\ge\bar q\). Match \(tm\) outsiders at independent uniform positions of \([M]\) to random seeds of \(S\). The expected survivors are \(q'x+(1-q')\bar q\,t\) per \(m\), and a fixed mean excess over \(\kappa m\) already makes the event non-negligible. So the method needs \(\kappa>q'(x+\delta't)\) with \(\delta'=\bar q(1-q')/q'\), and \(c^2=\kappa^2/\bar q\). The corner gives \(c^2>q'^2/\bar q\ge q'\). If \(\delta'\le1/s\), then \(\bar q\le q'/(s(1-q'))\), so \(c^2>q'^2/\bar q\ge s\,q'(1-q')\). The cap gives \(\kappa>k_1=842/1000\), so \(c^2>k_1^2/\bar q\ge k_1^2/q'\). Hence \(c^2>\max(q',\,s\,q'(1-q'),\,k_1^2/q')\ge1-1/s\): the first term covers \(q'\ge1-1/s\), the second \(1/s\le q'\le1-1/s\) (where \(q'(1-q')\ge\frac1s(1-\frac1s)\)), and the third \(q'<1/s\) (it exceeds \(5\)). The bound is approached only at \(q'=\bar q=1-1/s\). If \(\delta'>1/s\), the line point at \(t_0=4/5\) enters as in Proposition A2. A float grid over \((q',\bar q)\) with the line, the corner and the cap returns \(\min c^2=0.864000\) at \(q'=\bar q=0.864\), against \(1-1/s=0.863952\) ([lever_b.py](lever_b.py), [lever_b.log](lever_b.log)). **So no host law of positive density in its hull beats \(\sqrt{1-1/s}\) while the method sees only \((x,t)\).**

What escapes B0–B2: hosts of vanishing density in their hull (for example sets with two-dimensional additive structure, \(\{a+bK\}\)). There the floor \(\sqrt{\bar q}\) is empty, but the container and terminal-slope machinery, which lives on \([M]\) with \(m=\sqrt M\), does not apply either, so this is a different method, not a lever on this one.

*Comparison with [upper-hosts](../upper-hosts/NOTES.md) §§4–5.* The half-density hosts of Theorems 8–9 there have largest near-maximal **section** \((1/\sqrt2+o(1))\sqrt N\). That is exactly the floor \(\sqrt{\bar q}\) of B0 at \(\bar q=1/2\) (the averaging in B0 runs over Singer sections), so B0 explains why \(1/\sqrt2\) is optimal there. Those results bound sections only, not the full Sidon maximum. B2 shows that feeding such a host into the present terminal-slope method still gives at least \(\sqrt{1-1/s}\): the method's value does not depend on the host law. A host can only pay with a method that controls Sidon subsets outside the sections, the open step named in upper-hosts ("What would be needed").

## Lever (c): seed–terminal correlation and higher moments

**Proposition C1 (paper proof): only the exact mean can be gained.** Let \(G\) be a graph on \(n\le Am\) vertices. \(\alpha(G_q)\) is a function of \(n\) independent retention bits and changes by at most one when a single bit changes. McDiarmid's inequality gives
\[
 \Pr\big(\alpha(G_q)\ge\mathbb E\,\alpha(G_q)+\varepsilon m\big)\le e^{-2\varepsilon^2m/A}.
\]
There are \(e^{o(m)}\) terminal pairs, so a deletion step that bounds each pair separately works at \(\kappa\) as soon as \(\kappa>\limsup\mathbb E\,\alpha(G_q)/m\) over the retained pairs. Conversely, if retained pairs with \(\lim\mathbb E\,\alpha(G_q)/m>\kappa\) occur, then the same inequality applied to \(-\alpha\) shows \(\alpha(G_q)\ge\kappa m\) with probability tending to one, and no per-pair bound can rescue \(\kappa\). So second moments, higher moments and sharper large-deviation estimates add nothing beyond the **exact first moment**. Write
\[
 \mathbb E\,\alpha(G_q)=q\,\alpha(G)+q\delta\,\varphi(G)\,\big(n-\alpha(G)\big).
\]
Then Lemma 2, in first-moment form, says \(\varphi(G)\le1\), with equality for matchings plus isolates. Lever (c) is worth exactly what can be proved about the per-outsider charge \(\varphi\) on terminal graphs near the binding point. \(\square\)

**Fact C0 (paper proof).** The moment lemma is asymptotically exact on actual terminal pairs. In Proposition 6 of upper-slope with \(1/\sqrt2\le a<1\) (two representatives per residue at most), \(G\) is a perfect matching on all but \(O(L^2)\) of the two-representative fibres, plus isolated vertices. Its surviving independence number concentrates at \(q(a+\delta(1/a-a))m\), which equals the lemma's bound. So \(\varphi=1\) occurs, and a better deletion inequality must use structure that these lifts lack. Their slope is \(1+1/a\le1+\sqrt2\), far below \(s\), so they do not themselves bind.

**Proposition C2 (exact check, [lever_c.py](lever_c.py), [lever_c.log](lever_c.log)).** The charge \(\varphi\) of the basic local structures, where seeds are the maximum independent set:

| structure | \(\varphi\) (closed form) | at \(q=1-1/s\) | at \(q=0.81\) |
|---|---|---:|---:|
| matching edge (outsider with one private seed) | \(1\) | 1 | 1 |
| fibre clique \(K_p\) (one seed, \(p-1\) outsiders) | \((\delta-\delta^p)/((p-1)q\delta)\) | \(p=3\): 0.5680 | 0.5950 |
| outsider with \(d\) private seeds | \(\delta^{d-1}\) | \(d=2\): 0.1360 | 0.1900 |
| long alternating seed–outsider path or cycle (two seeds per outsider, two outsiders per seed) | \(1/(1+q)\) | 0.5365 | 0.5525 |

Enumeration over all \(2^n\) retention sets (Fractions) confirms \(\mathbb E\,\alpha(G_q)\le\) the lemma's mean for every listed graph up to 14 vertices, and the three finite closed forms exactly. Finite alternating cycles \(C_{2k}\), \(k=2,\dots,7\), have \(\varphi=0.882,0.795,0.729,0.680,0.644,0.617\) at \(q=1-1/s\), decreasing toward the limit. *Proof of the limit:* the retained part of a path is a union of runs, and a run of \(j\) vertices has independence number \(\lceil j/2\rceil\). The density of runs of length \(j\) per site is \(\delta^2q^j\), and
\[
 \sum_{j\ge1}\delta^2q^j\lceil j/2\rceil=\frac q2+\frac{q\delta}{2(1+q)},
\]
so each seed–outsider pair contributes \(q+q\delta/(1+q)\). The script checks the closed form against an exact partial sum (tail below \(10^{-12}\)), and the exact path means satisfy \(k(\varphi_k-1/(1+q))\to-1.5791\) (\(q=1-1/s\)). \(\square\)

Shared seeds therefore cut the charge much less than private ones. The first estimate in the task thread (post 28166) charged two seed neighbours at \(\delta^2\), the private case. That is too optimistic when outsiders share seeds, as some must once \(t>x/2\). (Two private seeds per outsider need \(x\ge2t\), impossible at the binding point \(t_0=4/5\), \(x_0\approx0.891\).)

**What 0.9 needs (exact, lever_c.py Part 3).** Suppose every retained terminal pair has \(\varphi\le\varphi_0\), and, as Proposition A3 requires, the cap is lowered to \(x\le c^2\) for \(t\ge1\). On the line \(x\le1-t/s\) (\(t\le1\)) with the corner, the supremum of \(x+\delta\varphi_0t\) is then \(1\) once \(\delta\varphi_0\le1/s\), so retention \(q=c^2\) works if \(\varphi_0\le\varphi_{\max}=1/(s(1-c^2))\). Mixing a fraction \(\theta\) of matched outsiders (\(\varphi=1\)) with the rest in one structure, the largest admissible \(\theta\) is:

| target \(c\) | \(\varphi_{\max}\) | rest: two private seeds | rest: long shared paths | rest: fibre triangles |
|---:|---:|---:|---:|---:|
| 0.92 | 0.8857 | 0.865 | 0.751 | 0.730 |
| 0.91 | 0.7914 | 0.748 | 0.540 | 0.496 |
| 0.90 | 0.7160 | 0.649 | 0.365 | 0.299 |
| 0.88 | 0.6031 | 0.487 | 0.090 | none |
| 0.85 | 0.4903 | 0.294 | none | none |

If every outsider sat on long shared paths and the caps followed, the method would give \(c=\sqrt{(s-1)/(s+1)}=0.87206\); fibre triangles give \(0.8817\) and two private seeds \(0.7945\) (floats).

**On the proved region (exploration, [lever_ac.py](lever_ac.py), [lever_ac.log](lever_ac.log)).** The float program of lever (a), with the proved region and charge \(\varphi=1\) for \(t<t_1\) and \(\varphi_0\) for \(t\ge t_1\):

| cap for \(t\ge1\) | \(\varphi_0\) | \(t_1=0\) | \(0.3\) | \(0.45\) | \(0.579\) |
|---|---|---:|---:|---:|---:|
| proved \(0.8427\) | any of \(0.75,\ (1+\delta)/2,\ 1/(1+q),\ 0.5\) | 0.91801 | 0.92191 | 0.92497 | 0.92871 |
| \(0.81\) | \(0.75\) | 0.90447 | 0.90951 | 0.91667 | 0.92493 |
| \(0.81\) | \((1+\delta)/2\), \(1/(1+q)\) or \(0.5\) | 0.90000 | 0.90951 | 0.91667 | 0.92493 |
| \(0.80\) | \((1+\delta)/2\), \(1/(1+q)\) or \(0.5\) | 0.89443 | 0.90556 | 0.91385 | 0.92324 |

With the proved cap every charge stops at the cap floor \(0.918\) of A3. Unlike a better slope in lever (a), a lower charge has to hold for small \(t\) too: keeping \(\varphi=1\) on \(t<0.3\) already costs about \(0.01\).

**Proposition C3 (paper proof): no gain from what is proved.** The facts established about terminal graphs are: (R1) \(S\) is a maximum independent set, so every outsider has a seed neighbour, and every independent set \(X\) of outsiders has \(|N_S(X)|\ge|X|\) (otherwise \((S\setminus N_S(X))\cup X\) is larger); (R2) maximum degree below \(2L\) ([upper-canonical-deletion §1](../upper-canonical-deletion/NOTES.md)); (R3) the quadruple, triple and excess counts of upper-slope §1, which concern positions; (R4) Theorem 5 and the packing lemma (1), which use the positions of \(S\) and of the outsiders, and use \(G\) only through the independence of \(S\). Edges between outsiders and seeds enter only through (R1). A matching plus isolates satisfies (R1)–(R2) with \(\varphi=1\), and by C0 such graphs are actual terminal graphs. So no bound \(\varphi<1\) follows from the present information, and lever (c) gives nothing on the current certificates. \(\square\)

A gain needs a new structural theorem about the edges of high-slope pairs, for instance: *in every retained pair, at least \(63.5\%\) of the outsiders lie on long seed–outsider paths with two seed neighbours each* (with the cap \(x\le0.81\) at \(t\ge1\), that gives \(0.9\) at the present slope). Edges come from recorded sums and differences (rules 2–4 of the refinement), and the refinement stops once all degrees are below \(L\), so seed-degrees between \(1\) and \(2L-1\) are all consistent with the rules. Whether high slope forces repeated conflicts is open. By the table above, such a theorem must cover pairs with small \(t\) as well, and it pays only together with the cap \(x\le0.81\) at \(t\ge1\) (A3), unless the charge on pairs with \(t\ge1\) drops below \(0.26\).

## Reproduction

From this folder, with Python 3. lever_c.py uses the standard library only. The others need numpy, and beta_profile.py also imports the shipped dual and checker of [upper-slope3](../upper-slope3/):

~~~sh
python3 -B lever_a.py > lever_a.log          # Part 1 exact (Fractions), Part 2 floats; ~20 s
python3 -B lever_b.py > lever_b.log          # floats, ~80 s
python3 -B lever_c.py > lever_c.log          # Parts 1-2 exact (Fractions), Part 3 exact table + two float bisections; ~60 s
python3 -B lever_ac.py > lever_ac.log        # floats, imports lever_a.py (numpy); ~80 s
OPENBLAS_NUM_THREADS=1 python3 -B beta_profile.py 2721 4000 300,320,360,400,480,600,768,960,1200,1536 3 > beta_profile.log   # ~3 min
~~~

lever_a.py asserts its exact Part 1 checks and stops on a failure. lever_c.py ends with `ALL EXACT CHECKS PASS`. Rerunning reproduces every log byte for byte, except the timings and the order of the parallel output lines in beta_profile.log (checked 2026-12-10: same \(\beta\) values).
