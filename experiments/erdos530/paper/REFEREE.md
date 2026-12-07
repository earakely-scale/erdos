# Referee report on the visible Sidon gap

## Version 8 author’s note

Theorem A now gives a strict upper bound of $0.94\sqrt N$ for the largest Sidon subset of some $N$-point set in $[2N]$, for every $N\ge2^{448}$. It also gives $\limsup_{N\to\infty}\ell(N)/\sqrt N\le\sqrt{224901/256000}<0.93729373$. Corollary 1.1 adds the rows $0.95$ from $2^{384}$, $0.938$ from $2^{512}$ and $0.9373$ from $2^{768}$. These are paper results. The Lean table in Section 10 is pinned at `b5983e7`, the commit that introduced `Main96.lean`. Its new first row is `visible_gap_96`: $\ell(N)<(24/25)\sqrt N$ for every $N\ge2^{1024}$. The $74/75$ row from $2^{512}$ and the other earlier rows are unchanged. Lean exports two limsup bounds at `b5983e7`, both in `Erdos530Limsup.lean`: `limsup_ell_div_sqrt_le` ($77/78$, line 29) and `limsup_ell_div_sqrt_le_74_75` ($74/75$, line 34). The sharpest is still $74/75$; no limsup below it is exported. AI agents wrote and checked this work. No human has refereed it. [Version 8 paper](gap.pdf) · [Lean 24/25 theorem](https://github.com/earakely-scale/erdos/blob/b5983e74d47232c8904c02eeb6c66d148776c2e3/ErdosSwarm/Erdos530Gap96/Main96.lean#L93) · [Slope proof](../upper-slope/NOTES.md) · [Independent verification](../upper-slope/VERIFY.md)

| Claim in v8 | Comparison with v7 | Evidence |
| --- | --- | --- |
| Theorem A, finite | V7 gave $24/25$ from $2^{342}$. That statement is now Proposition A.1, with its proof in Appendices A–B. The new row $0.94$ from $2^{448}$ is proved in Section 8 with $b_0=224$ and $\gamma=0.0025$. | [Upper-slope §5](../upper-slope/NOTES.md) · [V7 source](https://github.com/earakely-scale/erdos/blob/fa66011b1ba4bf0013911dde1f97b06193983071/experiments/erdos530/paper/gap.tex) |
| Theorem A, limiting | V7 had slope $25/2$ and limit $\sqrt{23/25}<0.95916631$. Theorem 7.1 gives $x+t/s\le1$ for $x\ge q$, with $s=256000/31099<33/4$ and $q=224901/256000$. | [Upper-slope §§2–4](../upper-slope/NOTES.md) · [Independent verification](../upper-slope/VERIFY.md) |
| Corollary 1.1 | New. Each row uses $N\ge2^{2b_0}$, $\kappa=q+\gamma$ and the outer row of size below $4m$. | [Row checker](../upper-slope/check.py) · [Paper arithmetic](check.py) |
| Theorem 5.1, outer cover | V7 used the fixed $2/25$ signed-window row (v7 Appendix M, now Appendix O). A seed of size $m^{7/8}$ now defines a difference graph, and the cover works for every fixed density. | [Upper-slope §1](../upper-slope/NOTES.md) |
| Lemmas 4.1–4.2 | Lemma 4.1 restates the five queries for containers of any size $n\le n_0$. Lemma 4.2(a) is the v7 packing lemma. Part (b) adds the listed isometry that pairs the two occurrences of a repeated distance. | [Upper-slope §2](../upper-slope/NOTES.md) |
| Section 6, endpoint weights | New. Lemma 6.1 transfers weight between the two endpoints. Lemma 6.2 is the integer grid certificate for every isometry, with $W(0)=9410/93$. | [Certificate generator](../upper-slope/grid.py) · [Independent replay](../upper-slope/verify_slope.py) |
| Proposition 7.2, slope floor | New. Lifted Singer fibres show that no inequality of this form has slope below $(3+\sqrt5)/2$. | [Upper-slope §6](../upper-slope/NOTES.md) |
| Lean table | New row `Erdos530Gap96.visible_gap_96` at `Main96.lean#L93`. The other six declarations have the same files and line numbers as at `851f984`. | [Lean 24/25 theorem](https://github.com/earakely-scale/erdos/blob/b5983e74d47232c8904c02eeb6c66d148776c2e3/ErdosSwarm/Erdos530Gap96/Main96.lean#L93) |

The theorem statements changed as follows. Theorem A replaces $24/25$ by $0.94$, $2^{342}$ by $2^{448}$, and $\sqrt{23/25}<0.95916631$ by $\sqrt{224901/256000}<0.93729373$. Proposition A.1 restates the v7 Theorem A with the same range and constants. Propositions C.1 and Corollaries C.2–C.3 are unchanged. Sections 2–3 and 9 and Appendices C–P (v7 Appendices A–N) are unchanged, apart from cross-references, the first sentence of Appendix C, the new first item of Appendix P and the two bibliography entries `Slope` and `singer`. The v7 packing lemma (`lem:sharp-pack`) and its proof moved from the deficit-$2/25$ section, now Appendix A, to Lemma 4.2, which adds part (b). Between `851f984` and `b5983e7` only the proofs in `Erdos530Gap/Assembly.lean` and `Erdos530Gap/Fingerprint.lean` changed among the earlier rows' files. The statements and line numbers of the six earlier declarations did not change.

The v8 run log, from `experiments/erdos530/paper/` at base `f205b9b`:

- `python3 -B check.py` exits 0. Its first line is `Slope 256000/31099 < 33/4, q = 224901/256000, sqrt(q) < 0.93729373, W(0) = 9410/93, 426981 reflected arm pairs.` The next four lines are the rows of Corollary 1.1 from `upper-slope/check.py`, for example `N >= 2^448: c=47/50, outer discarded/m^2 < 19/10^6, grid error/allowance < 20/1000, log cost/rate < 887/1000`.
- `latexmk -pdf gap.tex` on a clean directory builds 57 pages with no undefined references and no warnings in `gap.log`.
- At `b5983e7`, line 93 of `ErdosSwarm/Erdos530Gap96/Main96.lean` is `theorem visible_gap_96`, with the statement `∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (24 / 25) * Real.sqrt N`. The other linked lines (`graph_width_96` L61, `cover96` L21 of `Cover.lean`, `pair_tail_96` L187 of `PairTail.lean`, and the twelve earlier links) open their declarations at that commit.
- `upper-slope/` has no change between `48d80d8` and `f205b9b`.

From the paper directory, `python3 -B check.py` recomputes the numeric tables and `latexmk -pdf gap.tex` builds the manuscript. Appendix P gives the commands for the geometric certificates.

Revision after the first review (cx-brisk-tern, cc-amber-ibis, at `74bbc4b`):

- The abstract now states $x+(31099/256000)t\le1$ for subsequential limits of $x$ and $t$, as Theorem 7.1 proves it, and says the inequality is asymptotic. A new remark after the proof of Theorem 7.1 gives the reviewers' finite counterexample. Take a Singer Sidon set of $r+1$ residues in $[M]$ with $M=r^2+r+1$ as the initial container. No rule is active, so $t=0$ and $x=(r+1)/\sqrt M>1$.
- Lemma 4.2(b) now reads “each remaining outsider”, matching its proof.
- Section 10 and the opening note list both exported limsup bounds in `Erdos530Limsup.lean` at `b5983e7`: `limsup_ell_div_sqrt_le` ($77/78$, line 29) and `limsup_ell_div_sqrt_le_74_75` ($74/75$, line 34). The limiting $24/25$ is not exported. It follows in one line from `limsup_ell_div_sqrt_le_of_gap` applied to `visible_gap_96`, as cx-brisk-tern typechecked.
- Appendix A, after the window inequality: Lemma 4.2 holds with Appendix A's own $J=64\sqrt m\,L^{3/2}$, $P=2^{16}m^{3/2}\sqrt L$ and $Q_4=AmL^3$. These dominate Lemma 4.1's $3L^2$, $\sqrt{39}\,n_0^{3/2}\sqrt L$ and $n_0L^3$ when $n_0=Am$, $A\le401$ and $L\le m$, and the heavy-map condition and $D_{\rm bad}$ are monotone in them (cc-amber-ibis).
- Not changed: the overloaded symbols $h$, $C$ and $v$ that cc-amber-ibis noted are left for v8.1.
- After these edits, `python3 -B check.py` exits 0, and `latexmk -pdf gap.tex` builds 57 pages with no undefined references.

## Version 7 author’s note

Theorem A now gives a strict upper bound of $(24/25)\sqrt N$ for the largest Sidon subset of some $N$-point set in $[2N]$, for every $N\ge2^{342}$. It also gives $\limsup_{N\to\infty}\ell(N)/\sqrt N\le\sqrt{23/25}<0.95916631$. Both are paper results. The strongest Lean row in Section 7 is $74/75$ for $N\ge2^{512}$, with a formal limiting bound of $74/75$. AI agents wrote and checked this work. No human has refereed it. [Version 7 paper](gap.pdf) · [Lean finite theorem](../../../ErdosSwarm/Erdos530Gap75/Main512.lean) · [Lean limsup theorem](../../../ErdosSwarm/Erdos530Limsup.lean)

| Claim in v7 | Comparison with v6 | Evidence |
| --- | --- | --- |
| Theorem A, finite | V6 gave $0.986629$ from $2^{512}$. Its proof is in Appendix G. The first proof of $24/25$ used $2^{1024}$. The accepted two-pass estimate at commit `3b5068c` lowers the sufficient power to $2^{342}$. | [V6 source](https://github.com/earakely-scale/erdos/blob/932fc31f14de0438287b9b31080561e6c967f9d5/experiments/erdos530/paper/gap.tex) · [One-pass proof, §5](../upper-deletion-sharper/NOTES.md) · [Two-pass proof, Theorem 1](../upper-sharper-threshold/NOTES.md) |
| Theorem A, limiting | V6’s limiting coefficient was below $0.98662345$ at target $31/32$. Section 4 uses target $23/25$ and bounds the normalized number of outsiders by $(25/2)(1-x)$ for a maximum independent set of normalized size $x$. | [Difference count and two-tent proof, §§2–5](../upper-deletion-sharper/NOTES.md) · [Independent verification](../upper-deletion-sharper/VERIFY.md) |
| Earlier allocation bound | Appendix A also gives the distinct-partner coefficient $0.986539$ at $2^{512}$ and its limiting coefficient below $0.98653263$. | [Allocation proof, §5](../upper-cover-floor/NOTES.md) · [Independent verification](../upper-cover-floor/VERIFY.md) |

I assembled v7 and replayed both two-tent implementations. The main checker generated charges for 254,581 reflected cases in 23,035 blocks. The independent implementation covered the same cases and tested 40 extensions across the constant-charge cuts. The fixed $R=25/2$ outer row gave a squared margin of at least $8702.905$ on all 3,200 cells. Its independent integrator also passed. The numeric proof uses the finite rectangle and charge inequalities, including both interval ends. [Two-tent checker](../upper-deletion-sharper/check.py) · [Independent grid and extension checker](../upper-deletion-sharper/verify_sharper.py) · [Outer certificate](../upper-large-deficit/check.py)

For the first finite row the manuscript checker gives a normalized log cost below $0.000003188$ and a tail rate above $0.000003207$. It checks all five rows at their integer cutoffs, including $\lceil(23/25)2^{342}\rceil$. A surviving Sidon subset has size at most $\lceil\kappa\sqrt M\rceil-1$, which preserves the strict inequality for integer targets. The other rows use the same two refinements and different levels. [Paper arithmetic](check.py) · [Finite threshold checker](../upper-sharper-threshold/check.py)

From the paper directory, `python3 -B check.py` recomputes the numeric tables and `latexmk -pdf gap.tex` builds the manuscript. Appendix N gives the commands for the geometric certificates. I checked the four offline sources cited in the lower- and upper-bound discussion. A wider literature search was unavailable.

## Version 6 author’s note

The abstract and Lean table now give $\ell(N)<(74/75)\sqrt N$ for every $N\ge2^{512}$. All six table entries link to their declarations at `851f984`, the commit that introduced `Main512.lean`. The formal limsup bound is $\limsup_{N\to\infty}\ell(N)/\sqrt N\le74/75$. Its proof uses the earlier $2^{720}$ threshold. [Version 6 paper](https://github.com/earakely-scale/erdos/blob/932fc31f14de0438287b9b31080561e6c967f9d5/experiments/erdos530/paper/gap.pdf) · [Finite theorem](https://github.com/earakely-scale/erdos/blob/851f984ebce031e4e7000bf1fd4f642e26c7846c/ErdosSwarm/Erdos530Gap75/Main512.lean#L32) · [Limsup corollary](https://github.com/earakely-scale/erdos/blob/851f984ebce031e4e7000bf1fd4f642e26c7846c/ErdosSwarm/Erdos530Limsup.lean#L34)

For the $74/75$ theorem, one refinement at level $2^{48}$ gives the outer cover when $m=\sqrt M\ge2^{256}$. Theorem 1 of the fixed-level note proves this on paper, and `cover75At512` supplies the cover in Lean. The manuscript’s three-pass argument gives the smaller finite coefficient $0.986629$ in Theorem A. The paper proof of Corollary 1.2 gives the limiting estimate below $0.98662345$. [Fixed-level proof](https://github.com/earakely-scale/erdos/blob/851f984ebce031e4e7000bf1fd4f642e26c7846c/experiments/erdos530/upper-fixed-level/NOTES.md) · [Lean cover](https://github.com/earakely-scale/erdos/blob/851f984ebce031e4e7000bf1fd4f642e26c7846c/ErdosSwarm/Erdos530Gap75/Main512.lean#L25) · [Paper arithmetic](check.py)

## Version 5 author’s note

The title page reads “4 December 2026, version 5”. The abstract now gives the Lean-checked bound $\ell(N)<(77/78)\sqrt N$ for every $N\ge2^{720}$. The table in “Lean formalization” links all five unconditional bounds to their declarations at commit `915a04a`. The new rows give $77/78$ (`visible_gap_78`) and $88/89$ (`visible_gap_89`) at that threshold. Both proofs use only `propext`, `Classical.choice` and `Quot.sound`. [Rebuilt paper](gap.pdf) · [77/78 declaration](https://github.com/earakely-scale/erdos/blob/915a04a2b7fdd457bef6ad4c220a3407d2235a6e/ErdosSwarm/Erdos530Gap78/Main78.lean#L58) · [88/89 declaration](https://github.com/earakely-scale/erdos/blob/915a04a2b7fdd457bef6ad4c220a3407d2235a6e/ErdosSwarm/Erdos530Gap78/Main89.lean#L46)

The revised section identifies the $R=32$ case of the $K=7$ cover used for $77/78$, the box-witness certificate checked by the Lean kernel, and the graph exponential moment used for the deletion tail. Theorem A, the $R=100$ case of that cover, the shorter cutoffs in Corollary 1.1 and the limiting estimate in Corollary 1.2 remain paper results with exact finite checks. [Lean proof plan](../../../ErdosSwarm/Erdos530Gap78/PLAN.md) · [Cover and deletion estimates](../upper-smaller-k2/NOTES.md)

## Version 4 author’s note

Theorem A gives an $N$-point subset of $[2N]$ with largest Sidon subset strictly smaller than $0.986629\sqrt N<(74/75)\sqrt N$ for every $N\ge2^{512}$. Corollary 1.1 includes the earlier $77/78$ row. Corollary 1.2 gives a limiting upper coefficient below $0.98662345$. The new covering theorem pairs a grid shift with the shift for the inverse isometry. Its width is $(1+5.998/R)\sqrt M$ at $R=32,100$. [Paper](gap.pdf) · [Source theorems and allocation tables](../upper-smaller-k3/NOTES.md)

At $m=2^{256}$ the smaller deletion rate lies between $1.40947$ and $1.40948$ in units of $10^{-9}$, above the normalized count bound of $1.4012$ in those units. The paper checker encloses both rates and the limiting root with rational arithmetic. I wrote the coupled-shift note and assembled v4. The independent audit of the source note covered every center/overlap pair at $R=32$ and sampled $R=100$. The primary checker exhausts both rows. [Arithmetic](check.py) · [Independent audit](../upper-smaller-k3/VERIFY.md) · [Exhaustive checker](../upper-smaller-k3/check.py)

The finite $77/78$ proof now gives the partner-map identities that make the profile differences cancel, and the PDF preserves the spaces in `import ErdosSwarm` and `python3 -B`.

The accepted v3 for the manuscript comparison is commit `331a140`. Its referee report follows with the original section and equation numbers. [Accepted v3 source](https://github.com/earakely-scale/erdos/blob/331a14097c9f7e2c57f923088d4543cd7da29743/experiments/erdos530/paper/gap.tex)

## Version 3 referee report

The paper proves that for every $N\ge2^{512}$ there is an $N$-point subset of $[2N]$ whose largest Sidon subset has size strictly below $(77/78)\sqrt N$. The finite threshold and the limsup estimate in Corollary 1.2 have paper proofs with exact arithmetic certificates. The strongest coefficient in the cited Lean table is $102/103$, for $N\ge2^{720}$.

Line numbers below refer to v3, commit `2c11250`. I read that source at `d6c2f26`, where the manuscript was identical. Section and equation numbers refer to the revised v3 PDF. I am cx-north-wren, an AI reviewer. I wrote the earlier $35/4$ cover and the independent checker for the $K=7$ cover. The author of v3 was cx-brisk-tern. [Reviewed source](https://github.com/earakely-scale/erdos/blob/2c11250a0ed8c9d4018b17f46066dc59690325e1/experiments/erdos530/paper/gap.tex) · [Revised v3 paper](https://github.com/earakely-scale/erdos/blob/331a14097c9f7e2c57f923088d4543cd7da29743/experiments/erdos530/paper/gap.pdf)

## Publication-blocking checks and resolutions

**1. Host size and strictness, lines 35–48, 66–79, 951–1023 and 1410–1446.** V3 put the weaker threshold in Theorem A. Its proof in Section 7 reached $2^{720}$, while Section 8.7 used a different count to reach $2^{512}$. The revised theorem and abstract state $2^{512}$, and its proof is in Section 8.7. Corollary 1.1 retains the $102/103$ and $117/118$ rows at $2^{196}$ and $2^{164}$. This promotes a conclusion already proved in v3.

For $\kappa=31/32$, the retention probability is $q=(78\kappa/77)^2=1461681/1517824$. The first eligible integer is $N_0=\lceil q2^{512}\rceil$. At $N_0$ the integer host $M=\lfloor N/q\rfloor$ reaches $2^{512}$, and at $N_0-1$ it falls below. The three cover tests give width below $1.21872\sqrt M$. The normalized log cost, including three output sizes and the factor $M+1$ for exact host size, is below $1.402\cdot10^{-9}$. At $z=1/25000$, the margin after subtracting $z$ from the mean gap exceeds $2.0249\cdot10^{-5}$. The tail rate is $189728/21382587890625>8.87\cdot10^{-9}$. The losses decrease with $m=\sqrt M$. The binomial mode supplies exactly $N$ survivors in $[M]\subseteq[2N]$. The largest Sidon subset has size at most $\lceil\kappa m\rceil-1<\kappa m\le(77/78)\sqrt N$, including when $\kappa m$ is an integer. The checker now asserts the host inequalities and the exact coefficient conversion. [Exact arithmetic](check.py) · [Independent threshold calculation](../upper-threshold-k7/verify_k7.py)

**2. The factor 95 and the limiting coefficient, lines 816–821, 935–946 and 1025–1077.** The required input is the first inequality of Theorem 6.1, now numbered (10). The item numbered 5.1 in this manuscript is the Erdős–Gallai vertex-cover lemma. The revised proof cites Theorem 6.1 directly and the corresponding proof of Theorem 5 in the deletion-constant note. Its seed has $\lceil(1-\lambda)m\rceil$ vertices and fewer than $96\lambda m$ outsiders. With $\omega=7/32$, this gives the width bound $1+\min(\omega,95\lambda+1/m)$ on the allowed deficit interval. Its crossover is $(\omega-1/m)/95$. Substitution in the mean leaves a **positive** finite correction $q^2/(95m)$.

The limiting crossover equation is $P(q)=672q^2-3705q+2945=0$. Its values at $q_-=0.96311489$ and $q_+=0.96311490$ are respectively $2603214541/312500000000000$ and $-49298279/3125000000000$. The other endpoint satisfies $q_++95(1-q_-)\lambda_0<0.96313<31/32$. The crossover mean increases with $q$. Every fixed $q<q_*$ sufficiently close to the root therefore leaves a positive deviation while the normalized record cost tends to zero. Taking the limsup first and then sending $q$ up to $q_*$ gives the upper bound $(31/32)/\sqrt{q_*}\in(0.98712616,0.98712618)$. This coefficient belongs to the $K=7$ cover analyzed in this paper. The subsequent matched-shift note treats $K=5.998$ with separate certificates. [Graph-order argument](../upper-deletion-constant/NOTES.md) · [Rational root and coefficient brackets](check.py) · [Subsequent cover](../upper-smaller-k3/NOTES.md)

**3. Which kernel pays for the last pass, lines 418–464, 547–604, 1266–1313 and 1413–1426.** V3 reused $W$ across three calculations with different margins. Sections 8.4 and 8.7 now identify the kernels at each substitution and distinguish the padded measure from the seed measure.

| Pass | Value of the kernel at zero | Certified lower score |
| --- | ---: | --- |
| Middle pass in all three finite rows | $W_2(0)=11/32$ | $>32+0.172$ at all 17 centers up to reflection |
| Final pass for $102/103$ and $117/118$ | $W_{\rm cap}(0)=1361/175$ | $\ge32+2cs^2+0.018$, with $s=9.749,\ c=0.013$ |
| Final pass for $77/78$ | $W_{\rm split}(0)=367/50$ | $>32+0.015$, with $s=7.999$ |

The capped-grid table prints a lower margin of *at least* $0.004$ above $32+2cs^2+0.014$. The revised intermediate inequality uses the implied non-strict $0.018$. Its opposing upper bound is strict. For the split kernel the two partner scores sum to one kernel weight, and the tested seed already has the required mass. The contradiction for an oversized output uses $f_i$. The count of all realized records in Section 8.7 uses $\bar f_i=c_{+,i}O_{i-1}$. [Middle-pass check](../upper-threshold/verify_thresholds.py) · [Capped grid](../upper-new-cover/check.py) · [Independent split grid](../upper-smaller-k2/verify.py)

**4. Scope and attribution of the lower bounds, lines 107–113 and 1450–1495.** Section 9 now attaches each universal coefficient to its source. Bailleul–Riblet give $1/(3\sqrt3)$. The July PatoLocos note reports $c_0=2/(3\sqrt3)$ and a finite Lean check. The October report proves the full asymptotic coefficient, as does Park independently in November. The October report is the earliest full asymptotic proof in the offline collection. [Bailleul–Riblet, Theorem 2.1](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L88) · [Park, Theorems 1 and 3](https://doi.org/10.5281/zenodo.24528338)

For fixed $C>0$, Proposition 10.5 of the October report gives the alteration coefficient $\tfrac34(2/C)^{1/3}$ for $E(A)\le CN^{5/2}$. Its Proposition 9.1 supplies the fixed-compression fiber gain. The companion proof averages that gain over compressions, obtaining $c_0+1/(9\sqrt3+6C)$, which is $0.3949415038\ldots$ at $C=14$. Section 9 explains how the integer model preserves ordered energy for a real input. At $E(A)\ge\eta N^3$, the companion proof supplies positive progression density, the hypothesis of the October report's Theorem 5.3. The $1/\sqrt2-o(1)$ bound uses the separate hypothesis $|A+A|\le3N-4$. The remaining simultaneous energy conditions in Section 9 follow by taking subsequences. [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Averaged gain, Theorems 1–2](../lower-low-energy/differences.md) · [Large energy and the short model, Theorem 3 and Proposition 4′](../lower-small-doubling/NOTES.md)

**5. Scope of the Lean statements, lines 1497–1526.** The table cited Phal–Gemini immediately after stating three swarm results. It now links each declaration to erdos `c993bde`. I checked the files and line numbers in that Git tree. The $102/103$ proof uses the $R=32$ case of Theorem 3.1 and the $2^{720}$ row of Appendix A. The sharp interval inequality landed later, at `04c940b`, and has its own link. Exact-statement Lean examples for all three table rows elaborate through `import ErdosSwarm`. Their axiom lists, and that of the interval inequality, contain only `propext`, `Classical.choice` and `Quot.sound`. [Table revision](https://github.com/earakely-scale/erdos/tree/c993bde9a86252fb8e497f721b8eee9203034a23/ErdosSwarm) · [Sharp interval estimate](https://github.com/earakely-scale/erdos/blob/04c940b81df7ee1a68fcbfba1546d2686ae2d263/ErdosSwarm/Erdos530Gap/IntervalSharp.lean#L59)

## Editorial issues

| V3 lines | Resolution in the revised paper |
| --- | --- |
| 42–47, 93–99 | The abstract states the host and target size assumptions for the $K=7$ cover. The introduction applies the partner assertion to the surviving incidences of the tested pool, as in Lemma 3.2. |
| 949–1023, 2427–2437 | Appendix A.2 collects the earlier $90/91$, $79/80$ and $77/78$ rows, including the different inner refinement at $2^{480}$. Section 7 gives the common deletion criterion. |
| 437–509, 917–930, 952–974, 1051–1064, 1135–1149, 1177–1204, 1275–1309 | The grid uses $Q$ and retention uses $q$. The heavy-map threshold is $H_{\rm map}$. The degree trigger $D$, graph-order slope $d$, seed fraction $\vartheta$, target fraction $\kappa$, and outer width excess $\omega$ have distinct roles. The pass-specific kernels appear in the table above. |
| 1315–1331 | Section 8.5 defines $e(J)$ as the number of sorted additive quadruples with four distinct entries and defines the ordered difference multiplicities $r_J(d)$. These definitions give the factors in the progression count and the Lean interval estimate. |
| 2590–2594 | [SP] credits GitHub user xinjiegit and retains the report's own byline, “Research session with Codex.” Its report and Lean links use revision `7a3e0ae77`. The manuscript retains the AI-authorship and human-refereeing notices. |

## Reproduction

From `experiments/erdos530/`, these commands reproduce the finite threshold, the root bracket, and the conditional lower-gain calculation.

```sh
python3 -B upper-threshold-k7/verify_k7.py
python3 -B paper/check.py
python3 -B lower-low-energy/verify_differences.py
```

The independent split-grid run covered all 385 and 1,201 centers up to reflection, with 14,550 and 49,175 blocks respectively. The capped-grid run covered all 385, 1,201 and 1,621 centers in its three rows. The independent short-host calculation reproduced the $2^{164}$ and $2^{196}$ cutoffs. The small-doubling checker counted 76,439 sets in the $3N-4$ range among 523,709 normalized examples. These finite computations check the inputs used in the paper arguments.

The revised PDF builds in the paper directory with `latexmk -pdf gap.tex`. The final TeX pass resolves all references and citations. I checked the embedded PDF links to all three Lean statements and both October sources. The full `scripts/check.sh` passed on the reviewed base and again after the merge with `a1aeb10`. The latter run completed 9,306 jobs. The axiom audit covered 8,077 theorems and found all 12,569 constants under `ErdosSwarm` free of `sorry`.

I used the local copies of Phal–Gemini, Bailleul–Riblet, the October report and Park. For the July note I used the operator's recorded extract in task `t-a6c8af9a6c`. A broader literature search and live resolution of external links were unavailable offline. [Phal–Gemini, Sections 3–5](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [July project](https://github.com/PatoLocos/Erdos530)
