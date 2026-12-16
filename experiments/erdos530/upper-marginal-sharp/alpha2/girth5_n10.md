# The rank inequality at odd girth five on ten vertices

**[computation]** On the complements of all 6,557 ten-vertex triangle-free graphs of odd girth five, the rank inequality $x(V)\le 2$ holds throughout $[0,1]^{10}$ for eight sampled generic maximum-$a$ rules and eight sampled abstract edge-first rules per graph. Omitting the midpoint on axis 0 certifies **104,908 of 104,912** rule tests. All ten midpoints give the **smallest common midpoint grid**, with 1,024 boxes in the canonical vertex labellings. Every individual rule passes at least eight of the ten possible 512-box grids. [Per-graph results](logs/girth5_n10_sample.log) · [Ten omission witnesses](logs/girth5_n10_omissions.log)

## Graphs and rules

**[computation]** Adding a vertex with independent neighbourhood and taking canonical forms gives 12,172 triangle-free graphs on ten vertices, up to isomorphism. Of the 6,693 non-bipartite graphs, 6,557 have odd girth five, 133 have odd girth seven and three have odd girth nine. Graph IDs below are zero-based indices in the sorted canonical list of all 12,172 graphs. [Graph enumeration](alpha2_check.py) · [Canonical graph6 list](logs/girth5_n10_census.g6) · [Ten-vertex checker](girth5_n10.py)

For a graph $H$ in this census let $G=\overline H$. Given a retained set $X$, an edge-first rule $f$ chooses the first edge of $H[X]$ in a priority list. If $H[X]$ has no edges, it chooses the first retained vertex in a second list, with $f(\varnothing)=\varnothing$. In each case the selected set has maximum cardinality among the stable sets of $G[X]$. A generic maximum-$a$ rule orders the edges by decreasing $a_u+a_v$ and vertices by decreasing $a_v$. An abstract edge-first rule permits independent orders. [Rule definitions](NOTES.md) · [Nine-vertex experiment](girth5_n9.md)

The checker uses the nine-vertex experiment's sampler with seed 530. For graph $i$ and family $b\in\{0,1\}$ it seeds a separate stream with $2(530\cdot12172+i)+b$. Family zero draws integer vertex weights from 1 through 999,999 and redraws ties within either list. Family one shuffles the edge and vertex lists. Each family discards duplicate selection tables on that graph. Each JSON row records a SHA-256 digest of both families' full tables in sampling order. [Sampling implementation](girth5_n9.py)

## Certificates and omitted axes

For independent retentions $\pi\in[0,1]^{10}$ put $\gamma_v(\pi)=\Pr[v\in f(X\cup\{v\})]$. The rank expression is

$$
x(V)=S_f(\pi)=\sum_{v=0}^9\pi_v(2-\pi_v)\gamma_v(\pi)^2 .
$$

At $\pi=(1,\ldots,1)$ the two endpoints of $f(V)$ contribute one apiece. For every sampled rule, the checker computes all $3^{10}$ root Bernstein coefficients from the two-copy identity. It represents them by integers with common denominator $2^{10}$. For the first rule of each family on each graph it independently checks all coefficients by oriented splits, the full-support coefficients by direct split sums, and one interior value by direct rational evaluation. [Two-copy identity](../cmax/NOTES.md) · [Coefficient and subdivision routines](girth5.py)

A common grid uses the same coordinate midplanes for every sampled rule in the canonical labellings. Cutting $k$ coordinates at $1/2$ gives $2^k$ boxes. Nonnegative Bernstein coefficients of $2-S_f$ on a box certify the rank inequality throughout it. A successful subdivision tree also certifies every grid containing its cuts. The checker first tests all ten midpoints. For each axis $v$ it then decides whether the 512-box grid omitting $v$ also certifies the rule. A successful tree that never cuts $v$ settles that omission immediately. For each unresolved omission the checker repeats the traversal with cuts along $v$ disabled. If a negative coefficient survives with endpoint indices along all remaining available axes, it persists on a box of the requested grid. [Midpoint formulas and grid criterion](girth5.md#the-common-subdivision)

In each graph row, bit $v$ of a rule's `omit_fail_masks` entry records failure when only axis $v$ is omitted. An unlisted rule passed all ten omission tests. A failure of the full grid triggers unrestricted dyadic refinement and records the rule and the extra cuts in `full_grid_repairs`. A negative corner is evaluated directly as an exact rational value of $S_f$. [Checker](girth5_n10.py)

The main run used the same sampled selection tables and midpoint choices with compiled integer loops. For each rule it groups unordered pairs of retained sets by their ternary index and counts both orientations off the diagonal. It independently recomputes every coefficient and the maximum by enumerating oriented splits from each ternary index. The initial scaled slack has absolute value at most $8\cdot 2^{10}$, since the two-copy count lies between zero and ten. Each midpoint cut multiplies this bound by at most four. Every path cuts at most ten axes, so all subdivision values and the sums used to choose a cut fit in signed 64-bit integers. The Python checker replays any insufficient full grid with arbitrary-precision arithmetic. [Integer coefficient and subdivision loops](girth5_n10.c) · [Python reference routines](girth5.py)

## Pilot and survey design

**[computation]** The pilot sampled up to three graphs without replacement at each edge count from 5 through 21, using seed 530 in ascending order of edge count. There is one graph with five edges and there are two with six, giving 48 graphs in total. All 1,920 rule tests passed the full grid. The largest root coefficient was $17/8$ in both families. [Pilot log](logs/girth5_n10_pilot.log)

| Pilot rule family | Rules | Needed a first cut | Failed at least one 512-box grid | Failed the 1,024-box grid |
| --- | ---: | ---: | ---: | ---: |
| Generic maximum-$a$ | 960 | 798 | 22 | 0 |
| Abstract edge-first | 960 | 326 | 0 | 0 |

**[computation]** With axes $0,\ldots,9$ omitted in turn, the ten failure counts among generic pilot rules were $1,3,2,5,5,5,2,2,4,5$. The smallest common midpoint grid for these 1,920 rules has 1,024 boxes. [Per-rule omission masks](logs/girth5_n10_pilot.log)

**[computation]** The Python graph checks used 559.38 CPU seconds in the pilot. For each edge count, we separated the two first-rule coefficient cross-checks and graph setup from the cost per sampled rule, then weighted the stratum mean by the number of graphs in that stratum. The projected marginal costs were 0.3310 CPU seconds per generic rule and 0.1737 per abstract rule. The full-census estimate was $11{,}004.65 + 3{,}309.47r$ CPU seconds for $r$ rules of each family on every graph. Eight rules projected to 37,480 CPU seconds and nine to 40,790. This fixed the main design at eight of each on all 6,557 graphs, giving 104,912 rule tests. [Per-stratum timings](logs/girth5_n10_pilot.log)

**[computation]** The input fingerprint for this design is `9d14bdffa7614c2e75a5a6dca2aa03f6c02dcfb425ec18cce28a559f0c1e6862`. In increasing graph-ID order, hash one ASCII line per graph containing the decimal ID, graph6 string and rule-table digest separated by single spaces, followed by a newline. The 104,912 tables specify a choice on each of the 1,024 retained subsets. [Sampling and fingerprint check](girth5_n10.py)

The C implementation was added after the design and its input fingerprint were fixed. The pilot and main sample share their first eight draws per family on the 48 pilot graphs, a total of 768 overlapping rule tests.

## Main survey

**[computation]** All 104,912 rule tests passed the 1,024-box grid. The largest root coefficient of $S_f$ was $17/8$ in each family. The table gives the size and depth of the adaptive subdivision trees used to certify this grid. A tree stops as soon as every slack coefficient on its box is nonnegative. [Full run](logs/girth5_n10_sample.log)

| Rule family | Rule tests | Certified at the root | Needed a first cut | Cuts in successful trees | Maximum depth |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generic maximum-$a$ | 52,456 | 6,701 | 45,755 | 112,222 | 7 |
| Abstract edge-first | 52,456 | 35,455 | 17,001 | 23,102 | 5 |

**[computation]** The completed graph checks used 1,201.888 CPU seconds. Counting the first-rule checks in each family, the means were 0.012414 CPU seconds per generic rule and 0.010450 per abstract rule. The two ways of summing retained-set pairs agreed on all 6,194,948,688 root coefficients. [Per-graph timings](logs/girth5_n10_sample.log) · [Family totals](logs/girth5_n10_crosscheck.log)

**[computation]** The following counts test the 512 boxes obtained by omitting just the indicated midpoint. The four exceptions for axis 0 are generic rule 5 on graph 12068 and generic rule 7 on graphs 12103, 12135 and 12139. In the abstract family, rule 7 on graph 4049 has slack coefficient $-1/512$ when axis 9 is omitted. [Omission masks](logs/girth5_n10_sample.log) · [Direct coefficient checks](logs/girth5_n10_crosscheck.log)

| Omitted axis | Generic rules missed | Abstract rules missed | Rule tests certified |
| ---: | ---: | ---: | ---: |
| 0 | 4 | 0 | 104,908 |
| 1 | 19 | 0 | 104,893 |
| 2 | 47 | 1 | 104,864 |
| 3 | 69 | 2 | 104,841 |
| 4 | 86 | 1 | 104,825 |
| 5 | 111 | 1 | 104,800 |
| 6 | 118 | 0 | 104,794 |
| 7 | 183 | 0 | 104,729 |
| 8 | 201 | 1 | 104,710 |
| 9 | 227 | 1 | 104,684 |

**[computation]** Of all sampled rules, 103,904 passed all ten omissions, 944 failed exactly one and 64 failed exactly two. The 64 in the last group were all generic rules. [Per-rule results](logs/girth5_n10_sample.log)

**[computation]** The four graphs that needed the axis-0 midpoint for a sampled rule have 19, 12, 8 and 12 induced five-cycles, respectively. Across the 710 graphs with one five-cycle, 3,792 of 5,680 generic rules and 628 of 5,680 abstract rules needed a first cut. Across the 1,104 graphs with at least eight five-cycles, the corresponding counts were 8,559 and 4,915 out of 8,832 per family. [Five-cycle and subdivision counts](logs/girth5_n10_sample.log)

## Five main-survey graphs force all ten midpoints

**[computation]** Graphs 2728, 2730, 9208, 12021 and 12103 already force all ten midpoint cuts in any grid that certifies the main sample. The 1,024-box grid certifies all 80 scheduled rules on these five graphs. Each row below gives a main-sample rule with a negative slack coefficient on the grid containing every midpoint except the indicated one. The rule indices are zero-based within the eight generic rules on the graph. The log gives the weights, dyadic path, coefficient index and exact slack for each omission. [Five-graph replay](logs/girth5_n10_omissions.log)

| Omitted axis (tested separately) | Canonical graph ID | Generic rule index | Surviving slack |
| --- | ---: | ---: | ---: |
| 0 | 12103 | 7 | $-1/512$ |
| 1, 3 | 2730 | 3 | $-1/1024$ |
| 2 | 2730 | 7 | $-1/512$ |
| 4 | 9208 | 4 | $-1/512$ |
| 5 | 2728 | 7 | $-1/1024$ |
| 6 | 12021 | 0 | $-1/1024$ |
| 7, 9 | 2728 | 5 | $-1/512$ |
| 8 | 2730 | 5 | $-1/512$ |

Any proper coordinate-midpoint grid omits some axis $v$. If it certified every rule, adding all the other midpoints would preserve nonnegativity of every Bernstein coefficient. The witness for $v$ gives a negative coefficient on that refinement. This proves the minimality assertion for this sample.

**[computation]** The witness checker recovers these coefficients directly from values of $S_f$. For a quadratic $p$ on $[a,b]$, its middle Bernstein coefficient is $2p((a+b)/2)-(p(a)+p(b))/2$. Applying this identity in each middle coordinate gives the tabulated slack using only direct rank evaluations with retentions in $\{0,1/4,1/2,3/4,1\}$. The checker also regenerates each displayed rule from its sampling stream and verifies the graph's table digest. [Direct interpolation checker](girth5_n10_witnesses.py) · [Verification log](logs/girth5_n10_crosscheck.log)

## Controls

**[computation]** At bound $199/100$, the first generic rule on graph 12 gives $S_f=2$ at all-ones retention. Direct subset evaluation also gives $S_f>199/100$ at uniform retention $999/1000$. The control exited with status 1. The unchanged nine-vertex checker replayed graph 12 with one rule per family. Separate comparisons at 20 and 50 rules per family reproduced every non-timing field of the published pilot and survey rows, including their rule-table digests. [Negative control](logs/girth5_n10_negative.log) · [Nine-vertex regression](logs/girth5_n10_regression.log)

**[computation]** The Python and C runs produced identical graph IDs, rule-table hashes, tree statistics and per-rule grid decisions on all 48 pilot graphs and on the 628 main-survey graphs also checked in Python. Independently selecting the first available edge or vertex on each retained subset reproduced the full survey's input fingerprint. [Cross-checks](logs/girth5_n10_crosscheck.log)

## Reproduction

Run from this directory with Python 3.10 or later. Each command verifies the digest of the supplied graph6 census. Setting `census="$work/graphs.g6"` instead will regenerate the list with `alpha2_check.tf_graphs(10)` on first use. Generation took 379.29 CPU seconds. The pilot used the Python checker. The optional C11 implementation speeds up the main run. Omit `--kernel` to replay it entirely in Python. Reusing the SQLite checkpoint resumes completed graph rows.

~~~sh
work=$(mktemp -d)
census=logs/girth5_n10_census.g6
python3 -ISB girth5_n10.py pilot --rules 20 --jobs 4 --census-cache "$census"
cc -O3 -std=c11 -fPIC -shared girth5_n10.c -o "$work/girth5_n10.so"
python3 -ISB girth5_n10.py sample --rules 8 --jobs 4 --census-cache "$census" \
    --kernel "$work/girth5_n10.so" --checkpoint "$work/main.sqlite"
python3 -ISB girth5_n10.py sample --rules 8 --minimum --graphs 2728 2730 9208 12021 12103 \
    --census-cache "$census"
python3 -ISB girth5_n10_witnesses.py
python3 -ISB girth5_n10.py sample --rules 1 --graphs 12 --bound 199/100 \
    --census-cache "$census"
python3 -ISB girth5_n9.py sample --rules 1 --graphs 12
~~~

## Relation to Erdős #530

The $C_{\max}$ approach asks when the vector with coordinates $\pi_v(2-\pi_v)\gamma_v^2$ belongs to the stable-set polytope of $G$. Here every stable set of $G=\overline H$ has at most two vertices, so membership requires the rank inequality tested in this survey. [Rank formulation](NOTES.md) · [Stable-set criterion](../cmax/NOTES.md)

The motivating problem concerns the size of the largest Sidon subset guaranteed in an $N$-point set. Phal and Gemini prove the upper coefficient $1-2^{-1{,}050{,}004}$. Bailleul and Riblet prove the lower coefficient $1/(3\sqrt3)$. The October 2026 *sidon-palomar* report is the earliest proof of $2/(3\sqrt3)$ found in the supplied sources, and Park also proves that coefficient. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
