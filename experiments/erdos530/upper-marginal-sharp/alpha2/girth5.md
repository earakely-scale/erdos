# The rank inequality at odd girth five on eight vertices

**[computation]** For each of the 104 triangle-free graphs $H$ of odd girth five on eight vertices, 100 distinct generic maximum-$a$ rules and 100 distinct abstract edge-first rules satisfy the rank inequality on the **entire** retention cube $[0,1]^8$. In each family the rules were sampled. The maximum over retentions is exactly 2 for every rule tested. In the canonical vertex labellings, the same 128 boxes certify all 20,800 tests. [Per-graph log](logs/girth5_sample.log) · [Common subdivision](logs/girth5_grids.log)

**[exact computation]** For $H=C_5\sqcup 3K_1$, the inequality holds for **all 1,123,200 labelled abstract edge-first rules**, including all 36,720 generic maximum-$a$ rules. The enumeration gives 18,720 and 612 symmetry classes, respectively. For this graph the accepted marginal-polytope reduction also gives the rank inequality for every randomized maximum-cardinality rule. For the other 103 graphs the certificates here cover the two samples. [Exhaustive log](logs/girth5_exhaustive.log) · [Marginal-polytope argument](S7graphs.md#rank-inequality-at-arbitrary-retentions-proved)

## What is certified

Work on $G=\overline H$. An edge-first rule $f$ selects the first $H$-edge contained in the retained set $X$. If there is none, it selects the first available vertex in a separate list, with $f(\varnothing)=\varnothing$. A generic maximum-$a$ rule maximizes cardinality first. It orders the edges by decreasing $a_u+a_v$ and the vertices by decreasing $a_v$, with all comparisons within each list strict. The abstract rules allow arbitrary permutations of the two lists. [Rule definitions](NOTES.md)

Let $\pi_v$ be the independent retention probability, $\gamma_v$ the probability that $f$ selects $v$ when $v$ is forced present, and $\rho_v=\pi_v(2-\pi_v)$. The rank inequality is

$$
S_f(\pi)=\sum_{v=0}^7 \rho_v\gamma_v^2 \le 2 .
$$

At $\pi=(1,\ldots,1)$ exactly the two endpoints of $f(V)$ contribute, giving equality. Each $\gamma_v$ is multilinear in the other coordinates, so $S_f$ has degree at most two in each variable, including at the boundary.

**[proved, using the accepted two-copy identity]** Write $P(X)=\{v:v\in f(X\cup\{v\})\}$. The Bernstein coefficient of $S_f$ at $e\in\{0,1,2\}^8$ is the average of $|P(X)\cap P(Y)\cap(X\cup Y)|$ over pairs with $\mathbf1_X+\mathbf1_Y=e$. The checker groups unordered pairs of the 256 subsets by this sum. Within each group the two orientations have equal multiplicity, including the singleton diagonal groups. Thus multiplying each group average by 256 gives integer coefficients with one common denominator. [Two-copy identity, §2](../cmax/NOTES.md)

For slack $2-S_f$, nonnegative coefficients on a box certify the inequality there because the Bernstein basis is nonnegative and sums to one. To cut a coordinate at its midpoint, take any line of three coefficients $(a,b,c)$. With four times the old denominator the child triples are

$$
(4a,\ 2(a+b),\ a+2b+c),\qquad
(a+2b+c,\ 2(b+c),\ 4c).
$$

The checker uses arbitrary-precision integers. On a box with a negative coefficient it first checks the corners. A negative corner gives an actual value of $S_f$ which it recomputes from all subsets. Otherwise it chooses a middle index of a most negative coefficient, preferring the axis with the largest sum of the two neighbours. It visits both children. Reaching the depth limit raises an error. A grid with a surviving negative coefficient returns 2 when tested with `--axes`.

## The common subdivision

**[computation]** Cut coordinates $1,\ldots,7$ at $1/2$ and leave coordinate $0$ whole. Every sampled rule has nonnegative slack coefficients on the resulting $2^7=128$ boxes. This is the unique smallest Cartesian grid drawn from the eight coordinate midplanes in these canonical graph labellings. Among all 256 choices of midplanes, exactly two certify the sample. The other adds the cut at $\pi_0=1/2$, giving 256 boxes and a subdivision invariant under relabelling. [All grid choices](logs/girth5_grids.log)

To test a fixed grid, split only on its permitted coordinates, at most once on a path. If all coefficients on a box are nonnegative, so are those on its refinements by de Casteljau. If a negative coefficient has only endpoint indices along every remaining permitted axis, choose the child preserving that endpoint on each cut. The same negative value survives on a final box. Thus a successful tree certifies every finer grid and a failure excludes every coarser one. The checker uses these implications to test all choices against the same rule tables. The seven maximal grids that fail give a short certificate of minimality.

| Omitted axis, with all seven others cut | Graph index | Generic rule index, zero-based | Surviving slack coefficient |
| ---: | ---: | ---: | ---: |
| 1 | 407 | 70 | $-1/512$ |
| 2 | 97 | 50 | $-1/512$ |
| 3 | 97 | 78 | $-1/512$ |
| 4 | 201 | 76 | $-1/512$ |
| 5 | 85 | 48 | $-1/512$ |
| 6 | 131 | 0 | $-1/1024$ |
| 7 | 103 | 16 | $-1/1024$ |

With unrestricted axis choices, the checker actually used each of the eight axes, always at $\pi_v=1/2$. Every further cut was along a different axis of the same box.

| Sample | Rules needing a cut | Total cuts | Greatest depth | Cuts in a lower child | Cuts in an upper child |
| --- | ---: | ---: | ---: | ---: | ---: |
| Generic maximum-$a$ | 8,295 / 10,400 | 13,961 | 5 | 3,875 | 1,791 |
| Abstract edge-first | 2,248 / 10,400 | 2,712 | 4 | 393 | 71 |

In both families the largest original coefficient was $17/8$. The sampled run used 222.3 CPU seconds (289.6 seconds elapsed). The last two columns classify non-root cuts by the side chosen at the preceding cut. Both halves can need work. Even on those branches the next cut lies at the midpoint of a fresh coordinate.

| Vertex in the canonical $H$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Cuts for generic rules | 734 | 1,407 | 1,884 | 2,022 | 2,031 | 1,944 | 1,914 | 2,025 |
| Cuts for abstract rules | 156 | 321 | 432 | 423 | 403 | 366 | 309 | 302 |

## Exhausting one graph

**[proved enumeration reduction]** Take $C_5$ in cyclic order $0,1,2,3,4$, with isolated vertices $5,6,7$. This is graph 12 in the sorted canonical list used below, in a different labelling. It is the unique target with just five edges, so only five edge sums need ordering.

The automorphism group has order $10\cdot 6=60$. Send the winning edge $f(V)$ to $01$. The remaining cycle reflection interchanges $2$ and $4$, a nonedge whose winner is a single vertex. Choose the orientation giving $f(\{2,4\})=\{2\}$. The rule on pairs of isolates determines their total vertex order, which we normalize to $5,6,7$. Every labelled rule therefore has exactly one normalized representative, and every orbit has size 60.

There are $5!/2$ possible normalized vertex orders on the cycle and $4!$ orders on the remaining edges. For each of these 1,440 pairs, place the cycle vertices into five of the eight slots of the total vertex order and fill the other three with $5,6,7$. These 56 interleavings give all normalized lists. Compare their winners on **all 256 subsets** to count distinct rules.

For the generic subfamily, an order pair on the cycle is feasible exactly when the consecutive comparisons in both lists can hold strictly. The comparison rows have sum zero. Translating all five weights preserves them, and scaling by a positive constant gives an equivalent system $a\ge0$, $r\cdot a\ge1$ for every row. The accepted simplex checker accepts a floating-point candidate only after an exact rational verification and otherwise decides feasibility with fractions. All feasible points are checked against every row. Scale and translate each point to give core weights at least four and gaps at least four. The three isolates can then be inserted into any chosen slots, and a common scale clears denominators. The resulting integer weights reproduce each winner on all 256 subsets. A rule enters the generic subfamily if any realizing list has such a witness. [Exact feasibility routine](../search/near1.py)

**[exact computation]** Of the 1,440 normalized order pairs, 37 are feasible. Distinct full winner tables give the following counts.

| Family on $C_5\sqcup3K_1$ | Normalized lists | Distinct representatives | Orbit size | Labelled rules |
| --- | ---: | ---: | ---: | ---: |
| Generic maximum-$a$ | 2,072 | 612 | 60 | 36,720 |
| All abstract priorities | 80,640 | 18,720 | 60 | 1,123,200 |

Of the generic representatives, 329 pass on the original box and 283 need one cut at $\pi_1=1/2$. Of all abstract representatives, 16,220 pass on the original box, 2,342 need one cut and 158 need two. Every second cut is in the lower child. For the normalized abstract family it suffices to cut coordinates $0,1,2$ at $1/2$. Cutting all five cycle coordinates at $1/2$ gives one grid for every labelling with this cycle, with each isolate axis left whole. The largest original coefficient across the exhaustive family is $17/8$. [Exhaustive bisection statistics](logs/girth5_exhaustive.log)

The checker also applies the 60 automorphisms to check that each representative is normalized uniquely. In a separate seeded check, 1,000 freshly drawn labelled rules from each family normalize into the corresponding list. Enumeration and these checks took 8.3 CPU seconds. Certifying the 18,720 representatives took 179.2 CPU seconds, and the complete command used 191.9 CPU seconds (253.0 seconds elapsed). [Exhaustive run](logs/girth5_exhaustive.log)

## Per-graph certificates

**[computation]** The accepted triangle-free augmentation gives 410 graphs up to isomorphism, of which 107 are non-bipartite. Recomputing the shortest odd cycle gives 104 of girth five and three of girth seven. Each index below is zero-based in the sorted 410-graph list. The graph6 string encodes $H$. Each triple is the number of sampled rules requiring a cut, the total number of cuts, and the greatest path depth. CPU seconds include both families and their cross-checks for that graph. [Graph generator](alpha2_check.py) · [Full log](logs/girth5_sample.log)

| $H$ index | graph6 | Edges | Generic (split / cuts / depth) | Abstract (split / cuts / depth) | CPU s |
| ---: | --- | ---: | ---: | ---: | ---: |
| 12 | <code>G??Ggo</code> | 5 | 60 / 60 / 1 | 7 / 8 / 2 | 1.945 |
| 30 | <code>G??Gho</code> | 6 | 77 / 77 / 1 | 10 / 11 / 2 | 1.925 |
| 35 | <code>G??Hho</code> | 7 | 90 / 124 / 2 | 14 / 15 / 2 | 1.973 |
| 38 | <code>GG?Ggo</code> | 6 | 67 / 67 / 1 | 9 / 9 / 1 | 1.914 |
| 44 | <code>G?Ci@c</code> | 7 | 60 / 60 / 1 | 14 / 15 / 2 | 1.949 |
| 54 | <code>G??XQc</code> | 7 | 67 / 67 / 1 | 7 / 7 / 1 | 1.939 |
| 57 | <code>G??Hio</code> | 7 | 61 / 61 / 1 | 8 / 8 / 1 | 1.936 |
| 59 | <code>G?ChaK</code> | 8 | 73 / 95 / 2 | 15 / 16 / 2 | 1.985 |
| 80 | <code>G??Gjo</code> | 7 | 69 / 69 / 1 | 7 / 8 / 2 | 1.943 |
| 85 | <code>G??XrG</code> | 8 | 84 / 137 / 2 | 22 / 24 / 2 | 2.049 |
| 87 | <code>G??Hjo</code> | 8 | 84 / 113 / 2 | 18 / 23 / 3 | 2.019 |
| 90 | <code>G?D&#96;Qc</code> | 8 | 73 / 73 / 1 | 12 / 12 / 1 | 1.970 |
| 91 | <code>G@CaYW</code> | 9 | 71 / 114 / 2 | 22 / 23 / 2 | 2.027 |
| 93 | <code>G?CijO</code> | 9 | 86 / 150 / 3 | 34 / 46 / 3 | 2.111 |
| 95 | <code>G?CaZ_</code> | 8 | 86 / 143 / 2 | 24 / 30 / 3 | 2.073 |
| 97 | <code>G?KqZ_</code> | 10 | 86 / 176 / 3 | 27 / 35 / 2 | 2.232 |
| 102 | <code>G??ZJo</code> | 9 | 87 / 177 / 4 | 35 / 42 / 2 | 2.212 |
| 103 | <code>G??Jjo</code> | 9 | 76 / 135 / 4 | 23 / 26 / 2 | 2.085 |
| 110 | <code>G_?Hho</code> | 8 | 77 / 113 / 2 | 13 / 14 / 2 | 2.072 |
| 118 | <code>G@_IjG</code> | 9 | 77 / 114 / 2 | 20 / 23 / 2 | 2.097 |
| 120 | <code>G?_ZJ_</code> | 9 | 81 / 110 / 2 | 21 / 21 / 1 | 2.019 |
| 128 | <code>G?EBRg</code> | 9 | 79 / 112 / 2 | 22 / 25 / 2 | 2.049 |
| 129 | <code>G?EBZg</code> | 10 | 84 / 138 / 4 | 27 / 33 / 2 | 2.141 |
| 131 | <code>G?AJjo</code> | 10 | 84 / 165 / 4 | 21 / 28 / 2 | 2.197 |
| 147 | <code>G?DkRc</code> | 10 | 85 / 187 / 4 | 39 / 52 / 2 | 2.179 |
| 149 | <code>G?CmB_</code> | 8 | 64 / 64 / 1 | 6 / 6 / 1 | 1.964 |
| 158 | <code>GG?Gko</code> | 7 | 75 / 75 / 1 | 10 / 10 / 1 | 1.984 |
| 165 | <code>G?L?lC</code> | 8 | 60 / 60 / 1 | 10 / 11 / 2 | 1.967 |
| 166 | <code>G?D@&#92;_</code> | 8 | 73 / 73 / 1 | 11 / 14 / 2 | 1.988 |
| 171 | <code>G@P?&#124;W</code> | 10 | 82 / 112 / 2 | 18 / 19 / 2 | 2.120 |
| 186 | <code>G?Ca[g</code> | 8 | 68 / 68 / 1 | 15 / 16 / 2 | 1.991 |
| 189 | <code>G??iko</code> | 8 | 66 / 66 / 1 | 8 / 9 / 2 | 1.951 |
| 194 | <code>G@Ca[W</code> | 9 | 78 / 107 / 2 | 13 / 17 / 2 | 2.009 |
| 196 | <code>G?KqKS</code> | 9 | 79 / 111 / 2 | 23 / 25 / 2 | 2.060 |
| 201 | <code>G?Cq&#92;O</code> | 9 | 74 / 101 / 2 | 15 / 17 / 2 | 2.012 |
| 207 | <code>G?CiDc</code> | 8 | 60 / 60 / 1 | 9 / 9 / 1 | 1.947 |
| 208 | <code>G?CiLc</code> | 9 | 79 / 100 / 2 | 17 / 17 / 1 | 2.016 |
| 211 | <code>G??yTc</code> | 9 | 75 / 103 / 2 | 17 / 19 / 2 | 2.015 |
| 219 | <code>G??ZLo</code> | 9 | 81 / 118 / 2 | 18 / 21 / 2 | 2.046 |
| 220 | <code>G??Jlo</code> | 9 | 72 / 103 / 2 | 15 / 15 / 1 | 2.000 |
| 223 | <code>GG?yso</code> | 10 | 73 / 100 / 2 | 20 / 23 / 2 | 2.005 |
| 224 | <code>G@Oiko</code> | 10 | 90 / 149 / 3 | 29 / 35 / 3 | 2.107 |
| 225 | <code>G@OZCK</code> | 9 | 87 / 135 / 2 | 19 / 20 / 2 | 2.072 |
| 230 | <code>G?HZco</code> | 10 | 88 / 140 / 3 | 21 / 28 / 3 | 2.079 |
| 235 | <code>G?LJdg</code> | 11 | 81 / 172 / 3 | 25 / 31 / 2 | 2.184 |
| 262 | <code>G??XUc</code> | 8 | 71 / 71 / 1 | 9 / 10 / 2 | 1.984 |
| 265 | <code>G??Hmo</code> | 8 | 62 / 62 / 1 | 17 / 17 / 1 | 1.967 |
| 267 | <code>G?Che?</code> | 7 | 62 / 62 / 1 | 7 / 7 / 1 | 1.958 |
| 268 | <code>G?CheC</code> | 8 | 60 / 60 / 1 | 11 / 11 / 1 | 1.985 |
| 269 | <code>G?CheK</code> | 9 | 69 / 86 / 2 | 23 / 24 / 2 | 2.001 |
| 294 | <code>G??Gno</code> | 8 | 67 / 67 / 1 | 8 / 8 / 1 | 1.940 |
| 300 | <code>G??XvG</code> | 9 | 84 / 121 / 2 | 21 / 23 / 2 | 2.033 |
| 302 | <code>G??Hno</code> | 9 | 83 / 117 / 2 | 20 / 22 / 2 | 2.025 |
| 305 | <code>GAGHmG</code> | 9 | 68 / 68 / 1 | 10 / 11 / 2 | 2.017 |
| 306 | <code>G?Oxu_</code> | 10 | 85 / 111 / 2 | 15 / 17 / 2 | 2.051 |
| 307 | <code>G?HOvC</code> | 9 | 72 / 72 / 1 | 9 / 10 / 2 | 1.973 |
| 308 | <code>G@Ca]W</code> | 10 | 83 / 111 / 2 | 20 / 23 / 2 | 2.031 |
| 309 | <code>G?KRMG</code> | 9 | 68 / 68 / 1 | 8 / 8 / 1 | 1.965 |
| 310 | <code>G?CrUW</code> | 10 | 85 / 153 / 3 | 24 / 25 / 2 | 2.079 |
| 311 | <code>G?CjeG</code> | 9 | 89 / 147 / 2 | 21 / 22 / 2 | 2.172 |
| 314 | <code>G?Cin?</code> | 9 | 70 / 70 / 1 | 6 / 6 / 1 | 2.003 |
| 315 | <code>G?CinO</code> | 10 | 82 / 149 / 3 | 24 / 26 / 2 | 2.140 |
| 318 | <code>G?Ca^_</code> | 9 | 88 / 129 / 2 | 13 / 16 / 2 | 2.066 |
| 320 | <code>G?Kq^_</code> | 11 | 89 / 173 / 3 | 36 / 43 / 3 | 2.133 |
| 323 | <code>G??ZvG</code> | 10 | 85 / 200 / 4 | 34 / 41 / 2 | 2.203 |
| 327 | <code>G??ZNo</code> | 10 | 89 / 157 / 4 | 29 / 36 / 2 | 2.116 |
| 328 | <code>G??Jno</code> | 10 | 86 / 144 / 4 | 24 / 27 / 2 | 2.103 |
| 331 | <code>G@HYv?</code> | 11 | 87 / 178 / 3 | 40 / 50 / 2 | 2.188 |
| 335 | <code>G_?zto</code> | 12 | 81 / 154 / 4 | 23 / 34 / 3 | 2.188 |
| 336 | <code>GKCiSK</code> | 10 | 93 / 217 / 3 | 23 / 29 / 2 | 2.280 |
| 339 | <code>G?&#96;zv_</code> | 13 | 91 / 220 / 4 | 41 / 52 / 3 | 2.374 |
| 345 | <code>G?Ujd_</code> | 11 | 91 / 192 / 3 | 34 / 44 / 3 | 2.271 |
| 346 | <code>G?NAdC</code> | 9 | 85 / 130 / 2 | 19 / 20 / 2 | 2.205 |
| 353 | <code>G@PC&#124;W</code> | 11 | 89 / 159 / 4 | 31 / 36 / 2 | 2.249 |
| 354 | <code>G@TclO</code> | 11 | 98 / 308 / 4 | 48 / 74 / 4 | 2.454 |
| 357 | <code>G?Ptto</code> | 12 | 92 / 177 / 3 | 24 / 33 / 2 | 2.223 |
| 359 | <code>GG?{uo</code> | 11 | 79 / 113 / 2 | 18 / 19 / 2 | 2.180 |
| 360 | <code>G@OKnG</code> | 10 | 77 / 114 / 2 | 9 / 10 / 2 | 2.156 |
| 361 | <code>G@HKmo</code> | 11 | 92 / 240 / 5 | 40 / 46 / 2 | 2.291 |
| 362 | <code>G@DLMO</code> | 10 | 86 / 154 / 3 | 27 / 33 / 3 | 2.107 |
| 363 | <code>G@@&#92;UO</code> | 10 | 64 / 64 / 1 | 12 / 12 / 1 | 2.057 |
| 365 | <code>G?LTMO</code> | 10 | 98 / 244 / 3 | 34 / 45 / 2 | 2.399 |
| 366 | <code>G?H&#92;eo</code> | 11 | 80 / 138 / 3 | 23 / 32 / 2 | 2.227 |
| 367 | <code>G?DdU_</code> | 9 | 72 / 72 / 1 | 9 / 10 / 2 | 2.026 |
| 368 | <code>G?DlU_</code> | 10 | 83 / 123 / 2 | 19 / 21 / 2 | 2.175 |
| 370 | <code>G?LteO</code> | 11 | 88 / 195 / 3 | 34 / 45 / 3 | 2.332 |
| 371 | <code>G?H[v_</code> | 11 | 92 / 211 / 3 | 44 / 57 / 2 | 2.246 |
| 372 | <code>G?LLn_</code> | 12 | 88 / 205 / 4 | 45 / 61 / 3 | 2.250 |
| 374 | <code>G@CmMO</code> | 10 | 74 / 96 / 2 | 16 / 16 / 1 | 2.110 |
| 375 | <code>G@Ce]W</code> | 11 | 77 / 103 / 2 | 21 / 22 / 2 | 2.038 |
| 379 | <code>G?KueW</code> | 11 | 85 / 168 / 4 | 28 / 33 / 2 | 2.090 |
| 380 | <code>G?CnEg</code> | 10 | 79 / 119 / 2 | 22 / 24 / 2 | 2.009 |
| 381 | <code>G?KUNG</code> | 10 | 64 / 64 / 1 | 6 / 7 / 2 | 1.923 |
| 382 | <code>G?Cu^O</code> | 11 | 88 / 190 / 4 | 30 / 40 / 2 | 2.117 |
| 384 | <code>G?CmnO</code> | 11 | 89 / 268 / 4 | 36 / 49 / 3 | 2.223 |
| 386 | <code>G?CmF_</code> | 9 | 72 / 72 / 1 | 8 / 8 / 1 | 1.946 |
| 387 | <code>G?CmN_</code> | 10 | 91 / 167 / 3 | 26 / 30 / 2 | 2.086 |
| 388 | <code>G?Ce^_</code> | 10 | 93 / 222 / 3 | 38 / 47 / 3 | 2.214 |
| 392 | <code>G?Ku^_</code> | 12 | 92 / 346 / 5 | 53 / 72 / 3 | 2.398 |
| 397 | <code>G??^No</code> | 11 | 90 / 263 / 5 | 29 / 38 / 2 | 2.245 |
| 398 | <code>G??Nno</code> | 11 | 84 / 177 / 5 | 25 / 27 / 2 | 2.218 |
| 401 | <code>G?LuV_</code> | 12 | 94 / 246 / 5 | 34 / 52 / 4 | 2.331 |
| 405 | <code>G@Umf?</code> | 12 | 96 / 313 / 3 | 58 / 80 / 2 | 2.404 |
| 407 | <code>G?NNf_</code> | 13 | 95 / 287 / 5 | 42 / 55 / 2 | 2.234 |

## Reproduction and controls

Run from the directory containing this note with Python 3.10 or later. The standard-library checker imports the accepted graph, rule, split-sum, and exact-feasibility code. Per-graph seeds keep its samples reproducible even when one graph is replayed by itself. Each family is sampled until it contains 100 distinct rule tables on that graph. The abstract sample may overlap the generic family. [Checker](girth5.py)

```sh
python3 -ISB girth5.py sample
python3 -ISB girth5.py exhaustive
python3 -ISB girth5.py sample --grids
python3 -ISB girth5.py sample --bound 199/100
```

For the first rule of each family on each graph, the checker compares all $3^8=6,561$ coefficients with the accepted oriented-split implementation. It compares **all 256** full-support coefficients with the direct split sums, checks their maximum against `alpha2_check.py`, and evaluates the whole Bernstein form at $\pi_v=(v+1)/9$ against the exact subset probabilities. An additional eight-vertex full-support control achieves $17/8$ using the accepted $C_5$ weights and three lower-priority isolates. Together these give 209 cross-checked rules in the sampled run. The exhaustive run also cross-checks every hundredth representative. [Oriented-split coefficients](../linegraph/lg_check.py) · [Split sums](s7_check.py) · [Full-support reference](alpha2_check.py)

The first three commands return 0. The grid search took 205.3 CPU seconds (270.6 seconds elapsed) and reproduced the sampled run's rule-table SHA-256. To replay the omitted-axis-1 coefficient above, run `python3 -ISB girth5.py sample --graph 407 --axes 0 2 3 4 5 6 7` (exit 2). With bound $199/100$, the certifier returns 1 and prints the graph, weights and exact violation at $\pi=(1,\ldots,1)$. Direct subset evaluation also gives $S_f>199/100$ strictly inside the cube at uniform retention $999/1000$. [Grid search](logs/girth5_grids.log) · [Negative control](logs/girth5_negative.log)

The literature comparison used the supplied offline sources. For Erdős #530, Phal–Gemini give the upper coefficient $1-2^{-1{,}050{,}004}$, and Bailleul–Riblet prove the lower coefficient $1/(3\sqrt3)$. The October 2026 *sidon-palomar* report is the earliest proof of $2/(3\sqrt3)$ in that collection, and Park also proves this lower coefficient. The graph calculation here concerns the rank inequality for the retention model. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
