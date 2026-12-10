# Erdős #530 at \(47/50\) from \(2^{448}\)

For every \(N\ge 2^{448}\), the paper constructs an \(N\)-point subset of \([2N]\) in which every Sidon subset has size strictly less than \((47/50)\sqrt N\). The Lean plan reduces the corresponding bound on `Erdos530FC.ell` to the open lemmas below. The accepted root theorem is `Erdos530Gap96.visible_gap_96`, with coefficient \(24/25\) and threshold \(2^{1024}\). The new plan compiles separately, with placeholders in the open lemmas. [Paper, Theorem A](../../experiments/erdos530/paper/gap.tex) · [Proof of the slope bound](../../experiments/erdos530/paper/slope.tex) · [Finite row, §§1–5](../../experiments/erdos530/upper-slope/NOTES.md) · [Independent verification](../../experiments/erdos530/upper-slope/VERIFY.md) · [Lean interfaces](Plan.lean) · [Gap96 theorem](../Erdos530Gap96/Main96.lean)

`Erdos530FC.ell N` is the largest \(k\le N\) for which every \(N\)-element real finset contains a Sidon subset of size \(k\). The pinned FC package has no problem-530 module. The repository carries the verbatim definitions from Formal Conjectures PR #8984, also used by Gap96. The final line of `visible_gap_94` applies the existing `ell_lt_of_host` to a natural-number host, using its established transport to real finsets. [Definition](../Erdos530Real.lean) · [Host transport](../Erdos530Gap/Assembly.lean)

The standalone plan has 6 open lemma declarations. The root exports the scale identities, seed difference graph bound, seed graph records, terminal census, terminal independence bound, local representation bounds, outer cover assembly, count margin and large-event union bound, endpoint transfer, scaled score lower bound, radius choice, incidence error, finite width, leaf tail at tilt 56/55 and lower bound for the probability of exactly \(N\) survivors. The plan also proves the partner maps and the exact-host reduction, and assembles the stated bound from the remaining obligations. [Scale identities and shared definitions](Data.lean) · [Seed graph proof](SeedFacts.lean) · [Root-import checks](../../experiments/erdos530/plan-94/CheckSeedFacts.lean) · [Seed graph records](GraphRecords.lean) · [Records checks](../../experiments/erdos530/plan-94/CheckGraphRecords.lean) · [Terminal census](Census.lean) · [Terminal independence bound](AlphaUpper.lean) · [Independence checks](../../experiments/erdos530/plan-94/CheckAlphaUpper.lean) · [Local representation bounds](LocalReps.lean) · [Outer cover assembly](OuterCover.lean) · [Count margin and large event](LargeEvent.lean) · [Large event checks](../../experiments/erdos530/plan-94/CheckLargeEvent.lean) · [Scaled lower bound](ScaledLower.lean) · [Scaled lower bound checks](../../experiments/erdos530/plan-94/CheckScaledLower.lean) · [Endpoint transfer](Transfer.lean) · [Finite width](Width.lean) · [Finite width checks](../../experiments/erdos530/plan-94/CheckWidth.lean) · [Deletion probabilities](Probability.lean) · [Probability checks](../../experiments/erdos530/plan-94/CheckProbability.lean) · [Declarations and assembly](Plan.lean)

## Accepted Lean inputs

Gap96 already counts differences, ordered sums and progressions with `diffCount`, `sumCount`, `sum_choose_two_diffCount_le` and `progCount_sq_le`. Its degree, common-hit and heavy-list lemmas take variable bounds. In particular, `Discard96.discard_core` returns the actual isometry at each outsider. `tent_sum_le_96` bounds a tent of any positive width. The specialized `cover96`, `two_tent` and `pair_tail_96` use the earlier row's parameters. For the new row the plan uses the five-rule run `refinement_path`, the leaf count and census, the rounding identity `integral_shiftStep_eq`, the independent-set tail `indepTail_holds` and the final host transport `ell_lt_of_host`. [Gap96 representation counts](../Erdos530Gap96/RepBounds.lean) · [Discard core](../Erdos530Gap96/Discard.lean) · [Generic tent sum](../Erdos530Gap96/Energy.lean) · [Leaf census](../Erdos530Gap103/Census.lean) · [Rounding](../Erdos530Gap103/Rounding.lean) · [Tail](../Erdos530Gap78/Assembly.lean) · [Host transport](../Erdos530Gap/Assembly.lean)

## The finite row

Write \(m=\sqrt M,\ w=m^{1/16},\ \delta=31099/256000,\ q=1-\delta,\ \kappa=q+1/400,\ \eta=1/1600\). The outer cover must contain every Sidon target of size at least \(\lceil4m/5\rceil\). After an additional refinement, the deletion target is \(\lceil\kappa m\rceil\). The slope is \(s=1/\delta\). The grid gain is \(\beta=243/1000\), the radius error is \(\rho=1/160\), and \(2\delta=\beta-\rho^2\). Throughout this row \(w\ge2^{14}\).

Two choices adapt the paper to the accepted Lean library.

* Run the existing five-rule algorithm at \(L_1=\lceil3w^4/2\rceil\) and \(L_2=\lceil3w^2/2\rceil\). At \(u=w^4,w^2\), the density \(r=12/u\) satisfies \(18\le r\lceil3u/2\rceil\). The accepted record bound is therefore \(|F|\le r|C|\) and the logarithm of the number of leaves is at most \(r|C|(1-\log r)\). Also \(L\le2u\), the upper bound used in every incidence estimate in the paper. Thus the record fractions \(72/w^2\) and \(48/w^2\), and the energy bounds, all hold at these levels. `scaled_records` proves the two record inequalities. [Level-generic record and replay theorems](../Erdos530Gap103/Recorded.lean)
* Use one rational tilt \(y=56/55\) and one separating rate \(d_0=1/60000\). At \(w=2^{14}\), the normalized count including the exact-host cost is at most \(0.0000157878\) and the normalized tail exponent is at least \(0.0000177352\), on opposite sides of \(d_0\). `tilt_rate` proves the tail margin for every larger host using the accepted cubic logarithm enclosures. `count_rate` proves the uniform count margin by scaling \(w\) to its value at the cutoff. [Exact arithmetic for this plan](../../experiments/erdos530/plan-94/finite_row.py) · [Logarithm bounds](../Erdos530Gap78/Parameters.lean)

## The grid measurement

The published checker proposes charges with 40 iterations, then tests the nodal lower bound (8), the energy plus the largest common-shift price (9), and the required unit-charge shoulders. Replaying it with size counters gave the following totals. [Published checker](../../experiments/erdos530/upper-slope/grid.py) · [Measurement and sample generator](../../experiments/erdos530/plan-94/measure_grid.py)

| Measured quantity | Result |
|---|---:|
| Reflected arm pairs on the required stride | 426,981 |
| Passing block witnesses, including stretching bases | 40,380 |
| Extensible singletons, including every off-stride boundary length | 1,861 |
| Charge coordinates across the witnesses | 68,777,306 |
| Charge payload in a three-byte fixed-width encoding, before indexes | 206,331,918 bytes |
| Shift coefficients in a full \(2n+3\) sweep for each witness | 137,594,992 |
| Blocks whose transfer support can meet both endpoint pulses at one shift | 1,201 |
| Smallest certified surplus over \(\beta\) | \(13066385726017/2377419017158656000\), at \(n=356,\ i=40,\ldots,43\) |

The Python replay took 102 seconds on this checkout. A separate Lean calibration encoded each charge in 20 bits. It tested **every node and every shift** in each sampled row with `decide +kernel`, using 96-bit digits for packed convolutions. The profiler measured the following theorem type-checking times with Lean 4.33.1, `-j1`. The sample theorems report only `propext`. [Kernel timing checker](../../experiments/erdos530/plan-94/Replay.lean)

| Length \(n\) | Center | Cuts tested | Kernel time | Whole command |
|---:|---:|---|---:|---:|
| 320 | 0 | none | 1.32 s | 10.77 s |
| 1,860 | 0 | 930 | 86 s | 94.91 s |
| 3,720 | 1,860 | 930 and 2,790 | 194 s | 199.84 s |

For this checker, pricing all 68,777,306 coordinates at the shortest sample's time per coordinate gives **79 kernel-hours**. The two longer samples give **883 and 996 kernel-hours** by the same calculation. These are extrapolations from three cases. The complete Lean replay and a soundness proof linking the timing checker to `IntegerRow` are future work. The published full Python check and these three Boolean theorems are distinct verification results.

The price calculation needs two correlations at the **same** shift. In the notation of `IntegerRow`, \(D\) is the charge scale, \(D_K=16\cdot186^2\), \(p=D_K82^2\), \(b_j\) is the integer transfer numerator and \(H=H_{j+l}\) is the sum of endpoint envelopes. The numerator in units \(1/(Dp^2)\) is
\[
   p\sum_j c_j b_j H+256D\sum_j(b_jH)^2.
\]
Reversing the node vector gives coefficient \(n+2+l\) of the packed product. Both pulses are included before taking that coefficient. With \(D=65536,\ c_j\le4D,\ b_j\le869,\ H\le82^2\), there are at most \(2(82+2)\) nonzero terms per shift. These bounds keep each combined coefficient below \(2^{96}\). The nodal test uses the block's farther endpoint for the positive kernel and transfer terms, and the price uses its nearest point for the transfer upper bound. The checker uses exact rational comparisons after clearing denominators.

**A compression experiment.** At each of the 1,861 extensible singleton centers, reset all charges farther than \(r\) nodes from both ends and the center to the unit charge. Repair any deficient potential by raising its own charge by the ceiling of the deficit divided by the kernel diagonal. Recompute (8), (9) and the unit shoulders. At \(r=300\), **1,853 of 1,861** passed. The smallest gain was \(0.2381921\ldots\), at the left endpoint. At \(r=480\), **all 1,861 passed**, with smallest gain \(1294002329349913/5283153371463680>0.2449299\). All repaired nonunit entries lie within \(r+185\) nodes of an end or the center. This tests independent witnesses at the cuts. A shared profile and the interior blocks still need certification. [Exact localization experiment, `--shoulders`](../../experiments/erdos530/plan-94/measure_grid.py)

**Shorter stretching bases.** For the pair of arm lengths \((1160,1160)\), the Python checker validates both midpoint cuts and a gain of \(16107280239299671/63397840457564160>0.25406\). The paper's insertion argument then covers all 61,601 clipped stride pairs with both arms at least 1,160. For each of the 1,160 smaller left arms, the same checker finds a passing right-arm midpoint cut at a length from 1,000 to 1,600. Together these 1,161 bases use 1,981,861 charge entries and account for **274,751 of the 426,981 stride pairs**. The rays also reach every off-stride pair with right arm 1,860. Stretching in Lean is an open brief.

The remaining 152,230 interior pairs passed the original integer inequalities in 17,962 newly partitioned blocks. Counting these blocks together with the shorter stretching bases gives **19,123 witnesses and 20,410,275 charge coordinates**, a 70.3% reduction from the original replay. At three bytes per charge the resulting vectors still occupy 61,230,825 bytes before indexing. For the two-cut base alone, Lean checked the nodal constraints, all common shifts and both shoulders in **59.9 seconds** of kernel time, 65.55 seconds for the whole command. This sample theorem reports only `propext`. [Reproduce the exact checks and coverage count with `--cuts`](../../experiments/erdos530/plan-94/measure_grid.py)

## Cover and terminal graph briefs

Estimates below are one-hour member turns. The open briefs have their statements in `Plan.lean`. Shared parameters and predicates for the first briefs live in `Data.lean`. For a completed brief, an isolated fixture can restate its signature, print its axioms and exercise the indicated endpoint cases.

| Brief and statement | Source and dependencies | Estimate |
|---|---|---:|
| D0. Move the row constants and the predicates needed by the first active briefs into a shared module. `scale_facts` gives \(w^{16}=m,\ 2^{14}\le w\). | [Shared definitions and scale identities](Data.lean) | proved |
| S1. `seed_facts` gives independence of \(I\setminus T\) and \((hu)^2\le2M(hu+2e(U))\), where \(h=\lvert T\rvert\) and \(u=\lvert U\rvert\). | Upper-slope §1, first reduction. Each ordered adjacent pair contributes exactly one off-diagonal collision. [Lean proof](SeedFacts.lean) | proved |
| S2. `graph_records` gives one decoder per \(h=\lceil w^{14}\rceil\) seed, a positive-answer set of size at most \(1+4w^4\log M\), and a remainder of size \(\le4M/h\). | S1. The run queries a maximum-degree vertex while \(h\lvert U\rvert>4M\). Each positive answer removes at least \(h^2\lvert U\rvert/(4M)\ge\lvert U\rvert/(4w^4)\) vertices, so \(\lvert U\rvert\le Me^{-n/(4w^4)}\) after \(n\) positive answers. The decoder replays with membership in \(F\). [Lean proof](GraphRecords.lean) | proved |
| S3. `first_cover` gives cap \(6w^{18}\) and log count `firstCost M` for all Sidon targets of size \(\ge\lceil4m/5\rceil\). | S1–S2 and upper-slope §§1,5. Use the binomial cost for the fixed-cardinality seed. | 1–2 |
| F1. `scaled_records` bounds both \(\lvert F\rvert\) and the count of leaves for either level. | Proved from `fixed_card_le_of_level` and `leaf_count_of_level`. | proved |
| F2. `local_reps` bounds each positive difference and ordered sum of an independent set in a **terminal** leaf by \(3L^2\). | Sharper-threshold §1. The terminal pair queries bound equal-label matchings. | [proved](LocalReps.lean) |
| F3. `terminal_census` gives containment, maximum degree \(\le L\), \(Q_4\le n_0L^3\) and \(P^2\le39 n_0^3L\), where \(n_0\ge \lvert C\rvert,16L^2\). | Accepted census, terminal degree and progression energy. [Lean proof](Census.lean) | proved |
| P1. `mapped_packing` returns the survivors **and** the partner maps. The discarded count is bounded by `loss B S L J H P Q`. | Proved from Gap96 common hits, heavy-list packing and `Discard96.discard_core`. | proved |
| C1. `outer_leaf_size` bounds \(\lvert F\cup U\rvert <4m\) for leaves following a target in an S3 container. | F1, F3, P1 with a Sidon seed (\(J=2\)), upper-slope §1 (2)–(3). | 1–2 for the discard estimate, 1 for the width |
| C2. `outer_cover_of_parts` gives `OuterCover` with cap \(4m\) and log count `outerCost M`. | S3, C1 and F1. Take the union of the narrow outputs. `first_leaf_count` gives at most \(\exp(72w^{14}(1+\log m/4))\) first-level leaves per container, and \(72w^{14}=72m/w^2\). [Lean proof](OuterCover.lean) · [Root-import checks](../../experiments/erdos530/plan-94/CheckOuterCover.lean) | proved |

For S1, Cauchy–Schwarz counts collisions of \(T+U\) on at most \(2M\) labels. Equal nonzero signed seed differences have unique representations. While \(u\ge4M/h\), a maximum-degree query answered yes shrinks the live set by a factor at most \(1-h^2/(4M)\). For S2, replay using membership in the final positive-answer set, with a fixed tie order. For S3 the two costs are \(\log\binom Mh\le h(1+\log(M/h))\) and \((2+4w^4\log M)\log M\). Filtering decoded outputs by the cap preserves all required targets. [First reduction](../../experiments/erdos530/upper-slope/NOTES.md)

The accepted algorithm queries, in order, a vertex of graph degree \(L\), a pair in \(L\) stored triples, a vertex in \(L^2\) stored triples, a pair in \(L^2\) active quadruples and a vertex in \(L^3\) active quadruples. Thresholds mean “at least.” `follow`, `refinement_path`, `follow_fixed` and `leaves` implement the run, its containment and independent-set invariant, and its replay. At termination, the two pair queries give fewer than \(L\) stored triples and fewer than \(L^2\) active quadruples through each live pair. In an independent set, two disjoint pairs with a common sum or difference form an edge-free quadruple. Each stored triple in their union contains one full pair, and its third vertex identifies the other pair in the matching. Counting active quadruples and these triple incidences in both directions bounds the matching size by \(k\le L^2+2L-2\). Off-diagonal sums form one matching, with at most one extra diagonal representation. The parity of \(\lfloor a/d\rfloor\) at the lower endpoint splits each positive difference into two matchings. At \(L\ge12\), both ordered counts are at most \(3L^2\). [Five rules](../Erdos530Gap/Queries.lean) · [Invariants](../Erdos530Gap/RefinementPath.lean) · [Matching proof](../../experiments/erdos530/upper-sharper-threshold/NOTES.md) · [Root-import checks](../../experiments/erdos530/plan-94/CheckLocalReps.lean)

For F3, `leaf_census` bounds \(4Q_4\) by \(|C|(L^3+8L^2)\). `live_degree_le_of_bounded` and `edge_degree_of_query_eq_none` give the pointwise degree. The accepted `card_additiveQuadruples_le_edgeFree_add` uses ordered edges and gives \(Q_{\rm all}\le n_0L^3+3n_0^2L\). Combining `progCount_sq_le` with \(16L^2\le n_0\) and \(L\ge12\) gives the stated 39 even with that ordered-edge factor. For C1, take \(|S|=\lceil4m/5\rceil-|F|\) from the live target, so \(3m/4\le |S|\le m\). If possible, take \(\lceil3m\rceil\) outsiders and \(H=w^{10}\). The first census gives \(Q_4\le48w^{30},\ P\le160w^{29}\). The discard fraction in (3) is below \(0.000019\). The surviving distances avoid the seed and have at most two incidences per distance, contradicting \(|B||S|\ge9M/4\) and \(|B||S|\le2M+D\). [Census](../Erdos530Gap103/Census.lean) · [Leaf degree](../Erdos530Gap96/LeafDegree.lean) · [Quadruple completion](../Erdos530Gap78/GraphSize.lean) · [Progression energy](../Erdos530Gap96/Progressions.lean) · [Discard core](../Erdos530Gap96/Discard.lean)

## Endpoint transfer and grid briefs

| Brief and statement | Source and dependencies | Estimate |
|---|---|---:|
| E1. `transfer_budget` proves (5) for the common score \(W(z-y)+V(z-y)(p_R(y)-p_R(gz))\). | Upper-slope §2. The two endpoint transfers cancel at a repeated distance. Gap96 bounds the seed energy on the remaining distances and sums both tents. [Lean proof](Transfer.lean) · [Root-import checks](../../experiments/erdos530/plan-94/CheckTransfer.lean) | proved |
| G1a. Produce a compact, exactly checked family for `BaseRows`. Supply decoded blocks, coverage, cut witnesses, data bytes and measured kernel cost. | Grid §3, (7)–(9), the two compression experiments above, and the Gap96 W5c profile experiment. Independent of the cover. | 1–2 for the first profile trial, then re-estimate from its coverage |
| G1b. Prove the integer checker implies `IntegerRow` for every center covered by a passing block, and implies `Shoulder` where requested. | G1a format. Split into the nodal potential/energy decoder and the joint shift-price decoder. Use the packed convolution results. | 1–2 each |
| G1c. Kernel-replay all finite blocks and prove `base_rows`, including any off-stride clipped pair \((a,1860)\) and both cuts at \((1860,1860)\). | G1a–b. Give the coverage proof and time the slowest shard in a fresh checkout. | 1–2 for coverage and assembly after measured replay is practical |
| G2. `row_of_integer` converts the cross-multiplied test to `RowOK` for \(c_j/D\), all \(l\in\mathbb Z\). | Integer arithmetic in `IntegerRow`, grid (8)–(9). \(D>0\), \(s=n+2+l\), zero price outside the finite range. | 1 |
| G3. `stretch_rows` extends `BaseRows` to `AllRows` at every \(320\le n,\ 4\mid n,\ 2i\le n\). | G1c, G2. First extend the potential/energy, then extend the shift-price maximum. | 1–2 each |
| G4. `rounded_lower` gives the quadratic lower bound for nonnegative masses at the nodes, with both endpoint pulses at one common shift. | `AllRows`, equation (8) and the length-186 window Gram matrix. | 1–2 |
| G5. `continuous_lower` proves (6) for finite weighted atoms, with both signs of \(g\), endpoints and coincident atoms allowed. | G4, `integral_shiftStep_eq`. First prove the two grid interpolations and the common envelope shift, then integrate the finite sums. | 1–2 per piece |

For E1, `Matched` first excludes all positive distances occupied by \(S\). If two surviving incidences share a distance, applying the ordered partner conclusion both ways gives \(g_x(a)=y\) and \(g_y(c)=x\). Their transfer terms cancel. A singleton costs at most \(2W\), as does a restored discarded incidence. Each seed repetition is covered by \(\binom{r_S(d)}2\), which explains the precise `excessBound` passed to E1. The accepted `tent_sum_le_96` applies for arbitrary positive tent widths. Both terms of \(W\) therefore fit the right-rectangle bound \(2\sum_d W(Rd/M)\le M/R\). [Generic tent sum and energy counting](../Erdos530Gap96/Energy.lean) · [Representation counts](../Erdos530Gap96/RepBounds.lean)

For G1a, start with the 152,230 interior pairs left by the shorter cuts. Fit shared left-end, right-end and center profiles, retain separate merged profiles for short arms, and test the integer inequalities at the measured tight block \(n=356,\ i=40,\ldots,43\). Record the failing blocks, especially the 1,201 in the original replay where the two pulses can both be active. Check all clipped base pairs in Python before emitting Lean shards. Data size and kernel time for this shared representation are unknown. The Gap96 certificate used three profile types and 4,833 cases with a different kernel. [Earlier compression and benchmark](../../experiments/erdos530/grid-certificate-96/NOTES.md) · [Packed coefficient library](../Erdos530Gap428/Packed.lean) · [Endpoint probes](../../experiments/erdos530/upper-slope-probes/NOTES.md)

For G3, clip the ordered arms \((i,n-i)\) at 1,860. A clipped length can change \(n\bmod4\), which accounts for the extra boundary cases. At a shoulder insert unit nodes while translating the downstream nodes and center together as appropriate. Since \(\sum_jK_j=1\), every old potential is preserved, every inserted potential is one, and \(c^TKc\) grows by the number of inserted nodes. The transfer support stays on one side of the cut. The endpoint pulses are already separated by more than its diameter, so adding a node preserves the maximum over translations. At the double cut, transport the second cut with its nodes. [Stretch proof for this kernel](../../experiments/erdos530/upper-slope/VERIFY.md) · [Gap96 stretch model](../Erdos530Gap96/Stretch.lean)

For the shorter bases, first prove this insertion identity on one `IntegerRow` at scale \(D\), inserting charges equal to \(D\). That proof can be used both in G1c and G3 without assuming `BaseRows`. All tested right-arm lengths exceed \(2\cdot186+2\cdot82+3\). After inserting \(h\) nodes at an arm midpoint \(p\), the unit region contains \([p-186,p+h+186]\), so it contains the shoulder about the expanded arm's midpoint. On the two-cut base both center and reflected center are already beyond the support of the positive endpoint weight. [Shorter-base check](../../experiments/erdos530/plan-94/measure_grid.py)

For G4, \(K=(5/16)I+(11/(16\cdot186^2))B^TB\), where \(B\) takes length-186 window sums. Expanding the quadratic form at \(c\) retains \((5/16)\sum(z_j-c_j)^2\). Paying the common-shift term by completing each square gives the coefficient \(320/(4\cdot5/16)=256\) in `RowOK`. For G5 use one phase \(v\in[0,1)\) for the center and all atoms. The endpoint factors stay at the original coordinates as the piecewise-linear \(W,V\) are averaged. Reflect to the shorter arm and use symmetry of \(p_R\) on the whole line to make the transformed coordinate increase. All preimages of node \(j\) then land in \([j+l,j+l+2]\) in mesh units for the **same integer \(l\)**. `pulse` includes the cells touching the endpoint at a single point. An absent isometry in the paper can use any real isometry for the lower bound, since dropping the subtracted nonnegative penalty only increases the score. [Common-phase interpolation](../Erdos530Gap103/Rounding.lean) · [Gap96 rounding model](../Erdos530Gap96/Rounding.lean)

## Width, probability and final assembly

| Brief and statement | Source and dependencies | Estimate |
|---|---|---:|
| W1. `alpha_upper` gives \(\alpha\le(1+\eta/2)m\) for each final leaf. | F3, `card_le_of_few_additiveQuadruples`, `exists_indep_card_eq`. [Lean proof](AlphaUpper.lean) · [Root-import checks](../../experiments/erdos530/plan-94/CheckAlphaUpper.lean) | proved |
| W2. `packed_upper` gives a map family with total score \(\le R+E(w,R)\) at \(\lvert S\rvert \le2m,\ \lvert B\rvert \le2m/R,\ 1\le R\le R_*\). | F2–3, P1, E1, upper-slope §5 (11). | 1–2 |
| W3. `scaled_lower` bounds the same total below by \(2vR\lvert S\rvert/m-v^2(R-\beta)\), \(v=Rb,\ \lvert B\rvert \ge bm\). | G5 at each outsider with atom mass \(R/(mv)\), averaged using \(R\lvert B\rvert/m\ge v\) and `score_nonneg`. [Lean proof](ScaledLower.lean) · [Root-import checks](../../experiments/erdos530/plan-94/CheckScaledLower.lean) | proved |
| W4–5. `nearest_radius` chooses \(4\mid n,\ n\ge320,\ \lvert n/320-1/b\rvert \le\rho\). `error_row` proves \(E(w,R)<2\eta(1-\rho)R\). | Proved by rounding \(80/b\) and by a uniform rational upper bound on \(E/R\), respectively. [Lean proofs](Width.lean) | proved |
| W6. `width_of_bounds` gives \(\alpha+\delta(\lvert U\rvert -\alpha)<(1+\eta)m\) for every retained final leaf. | F3, W1–5, nearest-radius identity (10). The excess of W3 over \(R+2\eta vR\) equals \(R(\rho^2bv-(v-1)^2)\ge0\). [Lean proof](Width.lean) · [Root-import checks](../../experiments/erdos530/plan-94/CheckWidth.lean) | proved |
| T1. `count_rate` bounds the two log counts plus \(\log(M+1)\) strictly below \(d_0m\). | Proved from `scale_facts`, the log bound and the rational comparison below. [Lean proof](LargeEvent.lean) | proved |
| T2. `tilt_rate` gives \(d_0\le(\kappa-f)\log y-(1+\eta)\log(1+q(y-1))\). | Proved using `scale_facts` and Gap78's `log_cubic_bounds`. | proved |
| T3. `leaf_tail` bounds the probability of \((\kappa-f)m\) surviving independent vertices by \(\exp(-d_0m)\) on a width-bounded leaf. | T2 and the accepted `indepTail_holds`. | [proved](Probability.lean) |
| T4. `large_event` gives probability \(<1/(M+1)\) for any surviving Sidon target. | C2, F1, W6, T1, T3 and the finite union bound. `final_leaf_count` and `final_fixed_card` are the accepted record theorems at density \(12/w^2\). [Lean proof](LargeEvent.lean) · [Root-import checks](../../experiments/erdos530/plan-94/CheckLargeEvent.lean) | proved |
| H1. `exact_size_mass` gives probability \(\ge1/(M+1)\) of exactly \(N\) survivors for \(M=\lfloor N/q\rfloor\). | Sum `prob_retained_eq` over subsets of each size and compare consecutive binomial masses. | [proved](Probability.lean) |
| H2–3. `host_bounds` gives \(\sqrt M\ge2^{224}, M\le2N,\ \kappa\sqrt M\le(47/50)\sqrt N\). `host_of_events` extracts the exact host. | Floor inequalities, \(\kappa^2<(47/50)^2q\), H1 and the strict bound in T4. The two reductions are proved. | proved |
| Main. `visible_gap_94` applies `ell_lt_of_host` to that host. | The composition is written and type-checked. Export it after discharging the open lemmas. | ½ after inputs |

For W1, a maximum independent set has at most \(Q_4\le32w^{22}\) additive quadruples and size at most \(4m\). Thus \(|S|+3Q_4\le50m^{7/4}\). The accepted interval bound gives \(\alpha\le(1+52/w^2)m\). For W2 use \(H=w^{12},\ L\le2w^2,\ J\le12w^4,\ P\le80w^{25}\) and `excessBound` \(\le |S|+3Q_4\le4(4mL^3)\). The geometric score includes the discarded cost \(2D\), the seed repetitions, and the diagonal. `incidenceError` is their bound (11) with all three powers of \(R\) present. [Interval inequality](../Erdos530Gap/Interval.lean) · [Representations](../Erdos530Gap96/RepBounds.lean) · [Finite width derivation](../../experiments/erdos530/upper-slope/NOTES.md)

For W3 give each seed atom mass \(R/(mv)\) in G5 and multiply by \(v^2\). Averaging over outsiders uses \(R|B|/m\ge v\) and nonnegative scores. In scaled coordinates the integer map \(z\mapsto z+t\) translates by \(Rt/M\), and \(z\mapsto -z+t\) becomes reflection followed by translation by \(R(t-1)/M\). For W6 put \(x=\alpha/m,\ \lambda=1-x+\eta,\ b=\lambda/\delta\). The retained lower bound \(x\ge\kappa-f\) and W1 give \(\eta/2\le\lambda\le\delta\). Failure of the desired width supplies \(\lceil bm\rceil\) outsiders. W4 gives \(1\le R\le R_*=2\delta/\eta+\rho,\ v\ge1-\rho\), and \(\lceil bm\rceil\le2m/R\). The excess of the W3 lower bound over \(R\), divided by \(vR\), is at least
\[
  \beta b-2(1-x)-(v-1)^2/v
  \ \ge\ (\beta-\rho^2)b-2(1-x)=2\eta ,
\]
because \((v-1)^2/(vb)=(R-1/b)^2/R\). W2 and W5 contradict this with the same \(B,S,g,R\). [Finite-width verification](../../experiments/erdos530/upper-slope/VERIFY.md)

For T1, bound \(\log(M+1)\le2\log M\). Dividing the sum of the costs by \(m\) gives at most
\[
  \frac{122+(105/4)\log m}{w^2}
    +\left(\frac4m+\frac{4\log M}{w^{12}}\right)\log M .
\]
For \(z=w/2^{14}\ge1\), \(\log m=224\log2+16\log z\le(224\cdot7/10)z\), since \(\log z\le z-1\). Each resulting term is bounded by its value at \(z=1\). The exact comparison is in `finite_row.py`. For T3 put \(A=1+q(y-1)\) and \(B=1+(1-\delta^2)(y-1)\). The bounds \(\log(B/A)\le B/A-1=\delta(1-1/A)\le\delta\log A\) give \(B\le A^{1+\delta}\). With \(T=|U|-\alpha\ge0\), the accepted moment factor is \(A^\alpha(B/A)^T\le A^{\alpha+\delta T}\), also when \(2\alpha<|U|\). For T4, discard leaves with \(\alpha<(\kappa-f)m\) using monotonicity under restriction. Multiply the per-leaf probability by \(\exp(\mathrm{outerCost}+\mathrm{finalCost})\). T1 provides the strict comparison. [Graph tail](../Erdos530Gap78/IndepTail.lean) · [Gap96 union argument](../Erdos530Gap96/Large.lean)

For H1 the floor gives \(N<(M+1)q\le N+q<N+1\). Adjacent binomial probabilities increase up to \(N\) and decrease afterwards, so that term is at least the average \(1/(M+1)\), including \(N=0\). H3 uses the strict probability inequality to find exactly \(N\) survivors omitting the target. The ceiling in `seedSize` makes the resulting Sidon-size inequality strict. [Exact-size proof](../../experiments/erdos530/upper-slope/NOTES.md) · [Accepted survivor and host transport](../Erdos530Gap/Assembly.lean)

The original independent starting briefs after S1 were S2, F2, F3, E1, G1a, G2, the single-row insertion identity in G3, and G4 under `AllRows`. The certificate branch runs G1a–c → G3 → G4 → G5 → W3. The cover branch runs S1–3 and F3/P1 → C1 → C2. They join at W6/T4. The root theorem, the Results statement catalogue and its axiom audit use the accepted imports while these briefs are in progress.

## Reproduction and sources

From the repository root, with the built Lake packages linked, Python 3.10+ and NumPy available.

```sh
lake env lean ErdosSwarm/Erdos530Gap94/Plan.lean
python3 -B experiments/erdos530/plan-94/finite_row.py
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/plan-94/measure_grid.py
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/plan-94/measure_grid.py --shoulders
OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/plan-94/measure_grid.py --cuts
python3 -B experiments/erdos530/plan-94/measure_grid.py --sample 320 0 0 --output /tmp/Gap94Sample.lean
lake env lean -j1 -DwarningAsError=true /tmp/Gap94Sample.lean
python3 -B experiments/erdos530/plan-94/measure_grid.py --sample 2320 1160 1160 --cut 580 --cut 1740 --output /tmp/Gap94ShortSample.lean
lake env lean -j1 -DwarningAsError=true /tmp/Gap94ShortSample.lean
scripts/check.sh
```

Use `--sample 1860 0 0` and `--sample 3720 1860 1860` for the two larger measurements. The sample files are generated on demand. The plan has expected placeholder warnings. The parent build checks the accepted root and its axiom inventory.

The upper-bound background is the interval and random-host argument of Phal and Gemini. The lower-bound literature in the local archive includes Bailleul–Riblet's \(1/(3\sqrt3)\), the October 2026 sidon-palomar report (the earliest \(2/(3\sqrt3)\) proof found in the archive), and Park's \(2/(3\sqrt3)\) bound. Literature outside the supplied offline sources was unavailable for this plan. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
