# The rank inequality at odd girth five on nine vertices

**[computation]** On the complements of all 756 nine-vertex triangle-free graphs of odd girth five, the rank inequality holds on the entire retention cube for 50 sampled generic maximum-$a$ rules and 50 sampled abstract edge-first rules per graph. The proposed 256-box grid certifies **75,597 of 75,600** rule tests. Three generic rules need the remaining midpoint at $\pi_0=1/2$. Among all choices of coordinate midpoints, the **512-box grid is the smallest common certificate** for the sample in the canonical labellings. [Per-graph results and three repairs](logs/girth5_n9_sample.log) · [Witnesses for all nine omitted axes](logs/girth5_n9_structure.log)

## Graphs, rules and retentions

Let $G=\overline H$, where $H$ is triangle-free and has odd girth five. A rule $f(X)$ selects the first $H$-edge in the retained set $X$, falling back to the first available vertex in a separate order. It selects nothing on the empty set. For a generic maximum-$a$ rule the two orders are given by decreasing edge sums $a_u+a_v$ and decreasing vertex weights $a_v$. For an abstract edge-first rule they can be chosen independently. If vertices are retained independently with probabilities $\pi_v$, the rank inequality is

$$
x(V)=S_f(\pi)=\sum_{v=0}^{8}\pi_v(2-\pi_v)\,\gamma_v(\pi)^2\le 2,
\qquad
\gamma_v(\pi)=\Pr\!\left[v\in f(X\cup\{v\})\right].
$$

Equality holds at $\pi=(1,\ldots,1)$ because $f(V)$ is an edge. For a sampled rule a successful certificate covers every real $\pi\in[0,1]^9$, including the boundary. Edge lists sampled independently of vertex lists may also realize a generic rule. The counts refer to samples in each family. [Rank formulation and locality](NOTES.md) · [Eight-vertex certificates](girth5.md)

The canonical enumeration adds a vertex with independent neighbourhood to every triangle-free graph on one fewer vertex and removes isomorphic copies. It gives 1,897 nine-vertex graphs, including 778 non-bipartite graphs. The shortest odd cycle has length 7 in 21 and length 9 in one, leaving **756** of odd girth five. For each of these graphs the checker draws 50 distinct rule tables per family, using seed 530 and separate reproducible streams for each graph and family. Generic weights are independent random integers from 1 through 999,999, redrawn if any two vertex weights or two edge sums tie. The abstract sample shuffles both priority lists. Repeated tables within a family are discarded. [Enumeration and sampling](alpha2_check.py) · [Checker](girth5_n9.py)

## The fixed grid

In the canonical vertex labels, split coordinates $1,\ldots,8$ at $1/2$ and leave coordinate 0 whole. This gives 256 boxes. The accepted two-copy identity computes each of the $3^9$ root Bernstein coefficients of $S_f$ as a split average. The checker imports the eight-vertex sampler, exact coefficient calculation and de Casteljau recursion with the dimension supplied. All coefficients have common denominator 512 at the root, multiplied by four at each bisection. On a box with nonnegative slack coefficients the same is true on every refinement, so one leaf of the recursion may certify several of the 256 boxes. [Two-copy identity](../cmax/NOTES.md) · [Grid test and midpoint formulas](girth5.md#the-common-subdivision) · [Shared implementation](girth5.py)

A negative slack coefficient survives on a grid box if it has only endpoint indices along the available uncut axes. The checker then records the path, coefficient index and rational slack. It retries with the ninth coordinate midpoint allowed and, if necessary, with unrestricted dyadic bisection. A negative corner gives an actual violation, which it evaluates again by direct subset probabilities. For the first rule in each family on each graph it also compares **every** root coefficient with the separate oriented-split implementation, all 512 full-support coefficients with direct split sums, and the Bernstein evaluation at $\pi_v=(v+1)/10$ with a direct rational calculation. [Oriented-split coefficients](../linegraph/lg_check.py) · [Full-support sums](s7_check.py)

| Rule family | Rule tests | Needed a first cut | Failed on 256 boxes | Total cuts in successful trees | Maximum depth |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generic maximum-$a$ | 37,800 | 31,544 | 3 | 66,411 | 7 |
| Abstract edge-first | 37,800 | 9,962 | 0 | 12,861 | 6 |

The largest root coefficient of $S_f$ was $17/8$ in each family. The full run took **1,983.462 seconds elapsed** with two workers. Their graph checks used 3,517.361 CPU seconds in total. [Census log](logs/girth5_n9_sample.log)

| Canonical graph ID | Graph6 | Five-cycles | Generic rule index, zero-based | Surviving slack coefficient | Sufficient extra cut |
| ---: | --- | ---: | ---: | ---: | --- |
| 1887 | <code>H?Ku]Zo</code> | 16 | 30 | $-1/512$ | $\pi_0=1/2$ |
| 1890 | <code>H?CmnRo</code> | 13 | 14 | $-1/512$ | $\pi_0=1/2$ |
| 1890 | <code>H?CmnRo</code> | 13 | 45 | $-1/512$ | $\pi_0=1/2$ |

**[computation]** Omitting a different axis also fails. For each of the nine possible omissions, the structural replay gives a sampled generic rule with a surviving negative slack coefficient when **every other midpoint** is available. Restoring that midpoint certifies the rule. Every proper subset of the nine midplanes lies inside one of those nine insufficient grids. Since nonnegative Bernstein coefficients stay nonnegative under subdivision, this excludes all 511 proper subsets. The full grid certifies the three rows above directly and the other 75,597 tests by refinement. [Weights and paths for the three failures](logs/girth5_n9_sample.log) · [All nine omission witnesses](logs/girth5_n9_structure.log)

## Five-cycles and the first bisection

A single five-cycle can force a first bisection. Write $P(X)=\{v:v\in f(X\cup\{v\})\}$. For each induced five-cycle with vertex set $C$, examine the pattern in which all vertices of $C$ appear in exactly one of the two copies and every vertex outside $C$ is absent. Its root coefficient of $S_f$ is

$$
b_C(f)=\frac1{32}\sum_{X\subseteq C}\bigl|C\cap P(X)\cap P(C\setminus X)\bigr|.
$$

If $b_C(f)>2$ for even one $C$, the root box needs a cut for this Bernstein test. This implication follows from the two-copy formula and depends only on the rule restricted to $C$. The structural replay enumerates the 16 unordered complementary splits of each $C$ and checks that its rule tables reproduce the sample digests. A positive test identifies a particular five-cycle obstruction. [Locality and split averages](NOTES.md) · [Structural replay](logs/girth5_n9_structure.log)

**[computation]** This five-cycle test identified **all 31,544** generic rules that needed bisection. For abstract edge-first rules it identified **7,373 of 9,962** (74.0%). The other 2,589 abstract rules had a negative root slack coefficient at another pattern. The number of five-cycles also predicted how often a sampled rule needed a first cut. [Structural counts](logs/girth5_n9_structure.log)

| Five-cycles in $H$ | Graphs | Rules per family | Generic rules needing a cut | Abstract rules needing a cut |
| --- | ---: | ---: | ---: | ---: |
| 1 | 135 | 6,750 | 4,554 (67.5%) | 695 (10.3%) |
| 2–3 | 310 | 15,500 | 12,719 (82.1%) | 3,322 (21.4%) |
| 4–7 | 255 | 12,750 | 11,622 (91.2%) | 4,500 (35.3%) |
| 8–16 | 56 | 2,800 | 2,649 (94.6%) | 1,445 (51.6%) |

On the 34 graphs with no vertex common to all five-cycles, 96.8% of the generic rules and 45.1% of the abstract rules needed a first cut. On the other 722 graphs the rates were 82.8% and 25.5%. Both split and unsplit rules occurred on 740 graphs in the generic sample and all 756 in the abstract sample. These frequencies describe the two sampling distributions. [Breakdowns by edge count and cycle intersection](logs/girth5_n9_structure.log)

For the **extra cut beyond the proposed grid**, both exceptional graphs were among the 11 with $\deg_H(0)=3$. Every sampled rule on the 745 graphs with $\deg_H(0)\le2$ passed the 256-box test. Graph 1887 has one vertex common to all its five-cycles, and graph 1890 has none. [Per-graph data](logs/girth5_n9_sample.log) · [Breakdown by omitted-vertex degree](logs/girth5_n9_structure.log)

## Pilot and controls

The serial pilot took the minimum, quartiles and maximum of the 756 graphs ordered by edge count, then five-cycle count, then canonical ID. The five graphs had IDs 12, 1192, 623, 1732 and 1874, spanning 5 through 17 edges. It tested the first 20 rules per family per graph from the census streams. All 200 passed the fixed grid. The graph checks used 6.199 CPU seconds, and the entire command took 28.453 seconds elapsed. Scaling the per-rule measurement to 75,600 rules gave 2,343 CPU seconds, about 39 minutes, plus one graph enumeration. This was the basis for running the full graph census. [Pilot log](logs/girth5_n9_pilot.log)

The eight-vertex control replayed the published weight and priority streams on graphs 85, 97, 103, 131, 201 and 407. All 1,200 rules passed on the original 128 boxes. For each axis $1,\ldots,7$ the published rule again left a negative coefficient when that axis alone was omitted, with the same slack $-1/512$ or $-1/1024$. Restoring the missing midpoint certified each of those seven rules. On nine vertices, lowering the bound to $199/100$ produced an exact violation on graph 12, generic rule 0. Direct subset sums give $S_f=2$ at all-ones retention and $S_f>199/100$ at uniform retention $999/1000$. [Eight-vertex regression](logs/girth5_n9_regression.log) · [Nine-vertex negative control and exact fraction](logs/girth5_n9_negative.log)

## Reproduction

From this directory, run the following commands with Python 3.10 or later. They use the standard library. The negative control exits 1 after verifying its witness. The other commands exit 0.

~~~sh
python3 -ISB girth5_n9.py pilot
python3 -ISB girth5_n9.py sample --jobs 2 > logs/girth5_n9_sample.log
python3 -ISB girth5_n9.py structure
python3 -ISB girth5_n9.py n8
python3 -ISB girth5_n9.py sample --graphs 12 --rules 1 --bound 199/100
~~~

Each JSON row of the sample log identifies $H$ by canonical index and graph6 string. It records the number of five-cycles, the size of their common vertex intersection, and the number of rules needing at least one cut, total cuts, greatest depth and fixed-grid failures for each family. Cuts and depths count the final successful tree for each rule. The SHA-256 digest covers both families' complete lookup tables in draw order, with each selected subset mask encoded as an unsigned little-endian 16-bit integer. Per-graph CPU and run wall times vary with machine load. A single graph can be replayed with the sample command's `--graphs` option.

For the Sidon problem motivating the graph inequality, Phal–Gemini obtained the upper coefficient $1-2^{-1{,}050{,}004}$. Bailleul–Riblet obtained the lower coefficient $1/(3\sqrt3)$. The October 2026 *sidon-palomar* report is the earliest proof of $2/(3\sqrt3)$ found in the supplied literature, and Park also proves this coefficient. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
