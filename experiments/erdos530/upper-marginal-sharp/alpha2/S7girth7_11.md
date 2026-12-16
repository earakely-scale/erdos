# Eleven-vertex stopping graphs containing a seven-cycle

**[Exact computation]** Let $H$ have odd girth at least seven. Read the edges in priority order until the **induced** graph on their endpoints is first non-bipartite. Call this graph $J$, and write $W_0$ for the endpoints immediately before the stopping edge. If $J$ has eleven vertices and contains a seven-cycle, the conditional split average of the number of common pivots is at most two for every continuation and every fixed exterior assignment. All 936 stopping types satisfy this bound. The ambient support can be arbitrarily large. [Stopping rule](S7girth7.md#3-the-first-non-bipartite-induced-support-on-seven-or-eight-vertices) · [Exhaustive results](logs/s7_prefix11_check.tsv)

For the split, put each vertex of an intersection $I$ in both copies and assign each other support vertex independently to one of the two copies with equal probability. The winner of a nonempty copy is its highest-priority contained edge, or its highest-priority vertex if it has no edge. The empty copy has empty winner. A vertex is a common pivot if forcing it present makes it belong to the winner in both copies. S7 asks whether the expected number of common pivots is at most two. [Split and pivot definitions](S7girth7.md#1-a-paper-criterion-using-the-first-completed-odd-cycle)

**[Exact computation]** Together with the earlier results for smaller stopping graphs and for stopping graphs of odd girth at least nine, this establishes S7 whenever $J$ has at most eleven vertices. Any remaining odd-girth-seven case has a seven-cycle in $J$ and at least twelve vertices there. For graphs in which every relevant pattern satisfies S7, the two-copy rank reduction gives $x(V)\le 2$ on the complement. [Smaller stopping graphs](S7girth7.md#3c-ten-vertex-stopping-graphs-containing-a-seven-cycle) · [Odd girth at least nine](S7girth11.md#4-the-two-small-forest-ranks-at-length-nine) · [Rank reduction](S7graphs.md#rank-inequality-at-arbitrary-retentions-proved)

## Census

**[Exact computation]** Of the 1,094 non-bipartite eleven-vertex graphs of odd girth at least seven, 1,069 contain a seven-cycle. Exactly **936** can occur as $J$. Their prefix orbits number **396,139,935,726,912**. They give **806,941,696,162,612** prefix/intersection pairs and represent **179,746,266,168,764,640** labelled full edge orders across the census representatives. The first two types are a seven-cycle together with two disjoint edges or a disjoint three-leaf star, respectively. The two nineteen-edge types account for 40.3% of all prefix orbits. Type numbers increase with prefix-orbit count, breaking ties by graph6. The census gives the graph6, edge count, automorphism order and three integer counts for every type. [Full census](logs/s7_prefix11_census.tsv)

| Edges in $J$ | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Stopping types | 1 | 8 | 60 | 159 | 243 | 224 | 145 | 64 | 24 | 6 | 2 |

**[Exact computation]** The first enumeration uses the eleven-vertex graph census and the earlier-edge-set formula. If $F$ is the set of earlier edges, its endpoints must induce a bipartite graph and adjoining the stopping edge $e$ must cover all eleven vertices. Put $k=|F|$, let $m$ be the number of graph edges, and let $s$ count the automorphisms fixing each edge of $F\cup\{e\}$ individually. The contributions are $k!(m-k-1)!$ labelled complete orders and $k!s/|\mathrm{Aut}(J)|$ prefix orbits. Multiplying the latter by $2^{11-|W_0|}$ counts the intersections to test. [Formula and proof](S7girth7.md#3b-nine-vertex-stopping-graphs-containing-a-seven-cycle) · [Graph census](s7_graphs.py) · [Prefix inventory](s7_prefix9.py)

**[Exact computation]** The independent enumeration fixes a labelled $C_7$. An outside vertex has 15 possible cycle neighbourhoods, since neighbours at distance one or three would form a triangle or a five-cycle. Four ordered outside vertices and six optional edges among them give $15^4\,2^6=3{,}240{,}000$ attachments. The checker first orders the four neighbourhood masks and takes a representative under the 14 cycle symmetries. It then takes each outside-edge mask up to the permutations preserving those neighbourhoods together with a cycle symmetry. The sizes of these orbits sum to 3,240,000. After excluding shorter odd cycles it tests whether removing one or both ends of a candidate stopping edge leaves a bipartite graph without isolated vertices. Listing all edges of this remaining graph and then the stopping edge realizes such a prefix. [Independent enumeration](s7_prefix11.py)

**[Exact computation]** If an unmarked type has $c$ seven-cycles and occurs in $d$ labelled attachments to the fixed cycle, its automorphism order is $14\cdot4!\,c/d$. Indeed, choosing the cycle, its orientation and start, and the order of the four outside vertices gives $14\cdot4!\,c$ labellings. Each labelled attachment has $|\mathrm{Aut}(J)|$ preimages. The two enumerations agree on the entire set of graph6 identifiers and on each automorphism order. [Census comparison](logs/s7_prefix11_census.tsv)

## Pilot and exhaustive search

**[Computation]** The direct pilot samples 500 prefix orbits with replacement per type. It chooses $(F,e)$ with weight $k!s$, shuffles $F$ uniformly and evaluates every eligible intersection in the packed split table. A terminal coarse value above two triggers the exact projected-tail recurrence. The Python seed is 5,301,100 plus the type number. Scaling the measured evaluation time by the number of prefix orbits estimates the cost of direct enumeration. [Packed table and recurrence](s7_prefix9.py) · [Pilot driver](s7_prefix11.py)

**[Computation]** A second pilot estimates the CPU cost of plain traversal of the pruned C++ search tree. At each sampled node it times the evaluation of all immediate branches. If $d>0$ children need more work, it chooses one uniformly and adds $d$ times that child's estimate. Conditional expectation thus adds the costs of all live subtrees. Each type gets 500 independent draws with the Mersenne Twister seeded at 5,301,200 plus the type number. The projection adds the measured graph setup cost to the sample mean. The reported standard error is the sample standard deviation divided by $\sqrt{500}$. Timing overhead, scheduling and rare expensive subtrees can affect these estimates. [Tree sampler and exhaustive search](s7_prefix11.cpp)

**[Exact computation]** The search applies the monotone coarse split table and projected-tail recurrence of the ten-vertex proof. A certified proper prefix accounts for all eligible continuations below it. At each terminal prefix it reaches, it tests every $i\subseteq V(J)\setminus W_0$. Intersections meeting $W_0$ satisfy the bound by the two independent classes of $H[W_0]$. For each completed type the C++ search checks the labelled orders, prefix orbits and prefix/intersection pairs against the independent census. Its threshold certifies an upper bound of two. [Proof of the subtree test](S7girth7.md#3c-ten-vertex-stopping-graphs-containing-a-seven-cycle)

The implementation accepts at most eleven vertices and nineteen edges. A projected-tail candidate uses one of at most 30 bits. Distinct stopping prefixes have disjoint nonempty sets of full-order completions, and each prefix adds at most four intersections. The number of nodes in the complete permutation tree is $m!\sum_{j=0}^{m}1/j!<3m!$. Thus all the per-graph counters fit below $4\cdot19!<2^{59}$. The checker uses 64-bit integer counts. Compilation keeps its assertions active. [Eleven-vertex checker](s7_prefix11.cpp)

### Reusing an exhaustive subtree

**[Exact computation]** The optional memoized traversal uses the following equality test at a proper prefix with earlier edge set $F$ and endpoint set $U$. It records $F$, the coarse numerator at empty intersection, and one pivot mask $P(x)$ per mixed split of $U$. Here $x\sqcup y=U$, $x$ contains an edge of $F$ and $y$ contains none. The list of such $x$ depends only on $F$. On an active side the winner is $P(x)\cap x$. Its winner and pivots depend only on the copy's vertices in $U$. [Implementation](s7_prefix11.cpp)

To see why equal records suffice, fix a continuation and a descendant intersection $i$. The members of $i$ lie outside $U$, so the two copies partition $U$. When both sides are already active, their pivot masks stay fixed throughout the continuation. Their **total** contribution for empty intersection is determined by subtracting the mixed and both-inactive terms from the recorded coarse numerator. For $i$ it scales by $2^{-|i|}$, since all assignments outside $U$ had the same contribution at a fixed split of $U$.

On a mixed split the recorded mask determines the active side for every continuation. If an initially inactive side becomes active, its winner is the first appended edge it contains. Its pivots can be recovered using the set $F$ and the appended sequence. Indeed, on an inactive input $y$, every earlier edge contained in $y\cup\{v\}$ must contain $v$. The existence of such an edge depends only on $F$. This also determines the forced rewards on initially inactive inputs in the tail recurrence. When both sides start inactive the same argument applies to each side. Hence all later mixed terms, both-inactive terms and outstanding tail requests agree. Together with the fixed total these determine every descendant coarse and refined numerator. The canonical child edges also agree because the pointwise stabilizer of the earlier edges depends only on $F$.

A cache hit requires exact equality of the complete record. A hash selects one of 32,768 slots. The implementation starts caching at five listed edges in subtrees with at least 100 qualifying prefix orbits. Only completed subtrees with zero failures can supply later results. The checker adds their full prefix counts and the numbers of logical visits and refinements for the same traversal. Plain and memoized traversal therefore give identical integer columns.

### Projecting to the endpoints of a proper prefix

**[Exact computation]** The third traversal can certify a subtree even when the coarse average at its root exceeds two. Let $F$ be the listed prefix, $U$ its endpoints and $P(x)$ the pivot mask of an active copy. For a partition $x\sqcup y=U$ with just $x$ active, the vertices of $P(x)$ request pivots on inputs $T=y\cup\{v\}$. Each already active $T$ contributes its forced reward. On each remaining $T$, independently choose an edge of $J[U]$ or a singleton contained in $T$ to maximize the number of requests it serves. Add the exact both-active contributions, four per both-inactive split and the mixed reward in both orientations. The smaller of this sum and the coarse sum, divided by $2^{|U|}$, is the proper-prefix bound. [Request recurrence](S7girth7.md#3-the-first-non-bipartite-induced-support-on-seven-or-eight-vertices) · [Independent Python evaluation](s7_prefix11.py)

**Why it bounds the refined terminal test.** Fix a descendant stopping prefix, an eligible intersection $i$ and the split outside $U$. Since $i\cap U=\varnothing$, the split inside $U$ is uniform over its $2^{|U|}$ partitions. Consider the terminal tail lists maximizing the two mixed orientations in the recurrence. On a side already active at $F$, its pivots stay in $U$ and stay fixed. If the other side was inactive at $F$, its later choices on $y\cup\{v\}$ come from the appended prefix followed by its terminal tail list. With the exterior fixed, each eligible winner projects onto $U$ as an internal edge, a singleton or the empty set. An empty projection earns zero. The independent maximum on each request input bounds the reward of these projected choices. This also covers a later both-active split because the appended prefix already specifies both winners there.

A split with both sides inactive at $F$ contributes at most four in the terminal relaxation. A terminal both-inactive split is assigned four. In a mixed split, requested vertices outside the inactive copy belong to the active winner, and requested vertices inside it must lie in the single winning structure on that input. Each structure has size at most two. With both copies active every common pivot belongs to at least one winning edge. These bounds apply for each fixed exterior. Averaging over exteriors bounds the terminal tail numerator divided by $2^{11-|i|}$. The earlier coarse average also bounds the terminal coarse average by monotonicity. Consequently the proper-prefix bound dominates the smaller of the terminal coarse and fully optimized tail averages. A passing proper prefix thus accounts for every descendant that could otherwise require a terminal refinement.

For the native evaluation, write $Q=P(x)\cap y$. All requests for $v\in Q$ go to $T=y$. The remaining requests come from the at most two vertices in the active winner outside $y$. If such a $T$ is active, its winner contains the added vertex. For a fixed pair $(T,v)$ only $y=T$ and $y=T\setminus\{v\}$ can contribute. Thus each vertex has weight zero, one or two on each input. Let $D$ denote the vertices of weight two and $A$ all positive-weight vertices. An edge inside $D$ earns four. Otherwise an edge between $D$ and $A$ earns three. If neither exists, a nonempty $D$ or an edge inside $A$ yields two, and a remaining nonempty input earns one. The implementation subtracts the coarse mixed allowance and adds these per-input maxima. At a terminal pair above the coarse threshold it tries this bound first and runs the exact common-list recurrence if needed. [Integer implementation](s7_prefix11.cpp)

The checker tries this proper-prefix bound after four or more edges when the coarse test still exceeds two. The `projected` rows record how many pairs it covers in `proper_pairs`. The `refined` field counts terminal pairs actually reached by that traversal whose coarse numerator exceeds its threshold, including logical repetitions recovered from the cache. The log also records the number of successful proper-prefix tests in `proper_nodes`. All three traversals use the same orbit and pair totals.

## Results by stopping type

The census and both cost projections were posted in the task thread at entry 48271 before the exhaustive search began. The cheapest 852 types in that order had a projected cost of 21,561 CPU-seconds.

**[Computation]** Type 753 illustrates the uncertainty of an individual cost estimate. Its plain-tree pilot projected 3.68 CPU-seconds with a sample standard error of 1.39 seconds. Plain traversal took 298.24 CPU-seconds and memoized traversal took 7.62. Both certified all 31,279,307,760 intersections with 17,358,840 terminal refinements. Projecting to earlier endpoints certified the same pairs in 0.80 CPU-seconds, with 4,911,275 terminal refinements. The workers took new types in the pre-announced cost order. [Pilot](logs/s7_prefix11_pilot.tsv) · [Exhaustive run](logs/s7_prefix11_check.tsv) · [Memoized replay](logs/s7_prefix11_memo_replay.tsv) · [Projected replay](logs/s7_prefix11_projected_replay.tsv)

<!-- begin generated stopping-type table -->
**[Computation]** The direct pilot checked 468,000 sampled prefix orbits and 966,920 intersections, including 191 projected-tail refinements. It projected 9,517,523.6 CPU-hours for direct enumeration. The pruned-tree pilot projected 299.28 CPU-hours for plain traversal across the census, with an estimated aggregate standard error of 67.75 hours from the separate type samples. [Per-type pilots](logs/s7_prefix11_pilot.tsv)

**[Exact computation]** The exhaustive checker certified the upper bound of two for all 936 stopping types. The certified types cover 396,139,935,726,912 prefix orbits and 806,941,696,162,612 intersections. The projected bound at 16,900,843,114 proper prefixes certifies 445,896,581,761,242 of these pairs. The three traversals together reached 18,949,749,042 terminal pairs whose coarse numerator required refinement. [Exhaustive rows](logs/s7_prefix11_check.tsv)

**[Computation]** The 624 plain, 179 memoized and 133 projected-prefix checks took 3,170.7 native CPU-seconds in total. The pre-run pilot projected 1,077,390.5 CPU-seconds for plain traversal of these types. All cost ranks and projections below use that pilot. [Measured times](logs/s7_prefix11_check.tsv)

<details>
<summary>Certified types (936)</summary>

| Cost rank | Type | graph6 | Edges | Aut | Projected CPU-s | SE (s) | Pairs bounded | Proper-prefix pairs | Terminal refinements | CPU-s | Traversal |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 1 | <code>JK???CDA&#95;W?</code> | 9 | 112 | 0.002 | 0.000 | 8,280 | 0 | 0 | 0.002 | plain |
| 2 | 2 | <code>J???GSSEF??</code> | 10 | 84 | 0.002 | 0.000 | 20,880 | 0 | 0 | 0.002 | plain |
| 3 | 3 | <code>J??GhOoOC?&#95;</code> | 10 | 28 | 0.003 | 0.000 | 70,920 | 0 | 0 | 0.003 | plain |
| 4 | 4 | <code>J??Wp&#64;&#64;gE??</code> | 11 | 112 | 0.004 | 0.000 | 205,740 | 0 | 0 | 0.004 | plain |
| 5 | 7 | <code>J???GSSWCo?</code> | 10 | 4 | 0.016 | 0.001 | 392,880 | 0 | 0 | 0.013 | plain |
| 6 | 6 | <code>J&#64;???CDAeW?</code> | 10 | 8 | 0.022 | 0.003 | 385,560 | 0 | 0 | 0.016 | plain |
| 7 | 11 | <code>JG??GSS&#95;?o&#95;</code> | 10 | 4 | 0.026 | 0.002 | 894,360 | 0 | 0 | 0.020 | plain |
| 8 | 16 | <code>J???GV?L&#64;o?</code> | 11 | 8 | 0.027 | 0.003 | 1,478,640 | 0 | 0 | 0.020 | plain |
| 9 | 8 | <code>J&#64;???KIPCO&#95;</code> | 10 | 4 | 0.027 | 0.001 | 686,160 | 0 | 0 | 0.023 | plain |
| 10 | 10 | <code>J&#64;???CDQcW?</code> | 10 | 4 | 0.028 | 0.002 | 692,880 | 0 | 0 | 0.023 | plain |
| 11 | 9 | <code>J&#64;???CKPSS?</code> | 10 | 4 | 0.028 | 0.002 | 692,400 | 0 | 0 | 0.022 | plain |
| 12 | 12 | <code>J???GSSEF?&#95;</code> | 11 | 12 | 0.030 | 0.004 | 1,258,320 | 0 | 137 | 0.026 | plain |
| 13 | 23 | <code>J&#95;??GOoCpW?</code> | 11 | 8 | 0.034 | 0.003 | 2,529,360 | 0 | 0 | 0.024 | plain |
| 14 | 75 | <code>J??G&#96;DCeF??</code> | 12 | 4 | 0.036 | 0.002 | 11,372,760 | 0 | 0 | 0.029 | plain |
| 15 | 14 | <code>J????CKLUS?</code> | 11 | 8 | 0.037 | 0.003 | 1,416,240 | 0 | 0 | 0.026 | plain |
| 16 | 29 | <code>J??GhP?&#95;&#64;&#96;&#95;</code> | 11 | 4 | 0.038 | 0.003 | 4,144,800 | 0 | 0 | 0.037 | plain |
| 17 | 30 | <code>J???GSSMF??</code> | 11 | 4 | 0.041 | 0.003 | 4,167,840 | 0 | 0 | 0.032 | plain |
| 18 | 5 | <code>J????CDAfw?</code> | 11 | 48 | 0.045 | 0.008 | 275,700 | 0 | 1,283 | 0.049 | plain |
| 19 | 60 | <code>J???GORJF&#95;?</code> | 12 | 8 | 0.049 | 0.006 | 8,542,200 | 0 | 0 | 0.038 | plain |
| 20 | 62 | <code>J??G&#96;HG&#95;b&#95;?</code> | 11 | 2 | 0.053 | 0.005 | 9,230,040 | 0 | 0 | 0.041 | plain |
| 21 | 21 | <code>J???GOPGmW?</code> | 11 | 4 | 0.053 | 0.005 | 2,434,080 | 0 | 0 | 0.035 | plain |
| 22 | 46 | <code>J&#95;???KXH&#96;o?</code> | 12 | 16 | 0.059 | 0.007 | 6,453,960 | 0 | 0 | 0.039 | plain |
| 23 | 54 | <code>J??HaA?DHQ?</code> | 11 | 2 | 0.060 | 0.006 | 7,451,520 | 0 | 0 | 0.047 | plain |
| 24 | 90 | <code>J??G&#96;?EEV&#64;?</code> | 12 | 4 | 0.063 | 0.004 | 16,601,400 | 0 | 626 | 0.086 | plain |
| 25 | 18 | <code>J????GICvW?</code> | 11 | 6 | 0.064 | 0.006 | 1,926,240 | 0 | 80 | 0.053 | plain |
| 26 | 25 | <code>J???GSSWCo&#95;</code> | 11 | 4 | 0.064 | 0.009 | 3,701,280 | 0 | 0 | 0.049 | plain |
| 27 | 41 | <code>J???H?XQcg?</code> | 11 | 2 | 0.065 | 0.006 | 5,684,880 | 0 | 0 | 0.053 | plain |
| 28 | 49 | <code>J???GoILE&#64;?</code> | 11 | 2 | 0.065 | 0.004 | 6,621,360 | 0 | 0 | 0.054 | plain |
| 29 | 79 | <code>J?CaC?BBN&#95;?</code> | 13 | 8 | 0.068 | 0.015 | 13,690,680 | 0 | 0 | 0.044 | plain |
| 30 | 52 | <code>J??XQA?CHA&#95;</code> | 11 | 2 | 0.069 | 0.009 | 7,385,280 | 0 | 0 | 0.057 | plain |
| 31 | 40 | <code>J??G&#96;?FQC&#95;&#95;</code> | 11 | 2 | 0.073 | 0.009 | 5,612,040 | 0 | 0 | 0.050 | plain |
| 32 | 32 | <code>JG???KWEcH?</code> | 11 | 4 | 0.074 | 0.008 | 4,791,120 | 0 | 0 | 0.058 | plain |
| 33 | 59 | <code>J??GhP?KC&#64;&#95;</code> | 11 | 2 | 0.077 | 0.017 | 8,444,280 | 0 | 0 | 0.052 | plain |
| 34 | 92 | <code>J??Gc?eUBA?</code> | 12 | 4 | 0.077 | 0.018 | 19,946,100 | 0 | 0 | 0.050 | plain |
| 35 | 65 | <code>J???X&#95;KKME?</code> | 13 | 16 | 0.080 | 0.008 | 10,901,640 | 0 | 1,970 | 0.104 | plain |
| 36 | 109 | <code>J???hOKoN&#95;?</code> | 13 | 4 | 0.081 | 0.009 | 27,285,600 | 0 | 0 | 0.067 | plain |
| 37 | 50 | <code>J???GSSME&#64;?</code> | 11 | 2 | 0.082 | 0.015 | 6,626,400 | 0 | 0 | 0.059 | plain |
| 38 | 55 | <code>J??GiA?IHa?</code> | 11 | 2 | 0.082 | 0.014 | 7,457,280 | 0 | 0 | 0.050 | plain |
| 39 | 57 | <code>J&#95;?G?caD&#64;O&#95;</code> | 11 | 4 | 0.085 | 0.012 | 8,071,440 | 0 | 0 | 0.060 | plain |
| 40 | 104 | <code>J???hOK&#91;E&#64;?</code> | 12 | 2 | 0.088 | 0.011 | 22,692,960 | 0 | 0 | 0.062 | plain |
| 41 | 131 | <code>J???GoiTF??</code> | 12 | 2 | 0.088 | 0.013 | 36,233,520 | 0 | 0 | 0.076 | plain |
| 42 | 107 | <code>J???GSsMEA?</code> | 12 | 4 | 0.090 | 0.008 | 25,207,440 | 0 | 0 | 0.074 | plain |
| 43 | 44 | <code>J???Wg&#95;AM&#95;&#95;</code> | 11 | 2 | 0.091 | 0.016 | 6,420,960 | 0 | 1,594 | 0.121 | plain |
| 44 | 33 | <code>J???GOQHUP?</code> | 11 | 2 | 0.093 | 0.010 | 4,856,640 | 0 | 165 | 0.079 | plain |
| 45 | 28 | <code>J????cdQcW?</code> | 11 | 2 | 0.094 | 0.013 | 4,127,040 | 0 | 0 | 0.059 | plain |
| 46 | 127 | <code>J???&#96;HGBf&#95;?</code> | 12 | 2 | 0.094 | 0.009 | 34,021,440 | 0 | 0 | 0.079 | plain |
| 47 | 27 | <code>J???GccQKQ?</code> | 11 | 2 | 0.096 | 0.012 | 4,060,080 | 0 | 0 | 0.058 | plain |
| 48 | 81 | <code>J???Gp&#95;Icg?</code> | 11 | 1 | 0.097 | 0.010 | 14,627,520 | 0 | 0 | 0.073 | plain |
| 49 | 63 | <code>J&#95;???CLK&#96;w?</code> | 12 | 16 | 0.097 | 0.030 | 9,203,400 | 0 | 0 | 0.065 | plain |
| 50 | 58 | <code>J???GSSWDo?</code> | 11 | 2 | 0.098 | 0.022 | 8,173,680 | 0 | 0 | 0.065 | plain |
| 51 | 182 | <code>J??G&#96;F?TDO?</code> | 12 | 2 | 0.100 | 0.012 | 56,325,600 | 0 | 0 | 0.080 | plain |
| 52 | 47 | <code>J???Og&#95;&#64;mo?</code> | 11 | 2 | 0.100 | 0.016 | 6,492,960 | 0 | 0 | 0.061 | plain |
| 53 | 48 | <code>J???GS&#95;DMo?</code> | 11 | 2 | 0.101 | 0.011 | 6,499,440 | 0 | 0 | 0.074 | plain |
| 54 | 82 | <code>J???GTOLDO?</code> | 11 | 1 | 0.102 | 0.014 | 14,638,560 | 0 | 0 | 0.082 | plain |
| 55 | 106 | <code>J???WGpMEA?</code> | 12 | 4 | 0.105 | 0.018 | 24,837,000 | 0 | 0 | 0.099 | plain |
| 56 | 39 | <code>J??Gh?&#64;QK&#96;?</code> | 11 | 2 | 0.106 | 0.029 | 5,551,800 | 0 | 0 | 0.069 | plain |
| 57 | 37 | <code>JG???CLFCc?</code> | 11 | 4 | 0.107 | 0.033 | 4,864,800 | 0 | 0 | 0.053 | plain |
| 58 | 118 | <code>J??G&#96;?DAn&#95;?</code> | 12 | 4 | 0.108 | 0.024 | 31,163,160 | 0 | 0 | 0.081 | plain |
| 59 | 297 | <code>J??H&#95;ggoMA?</code> | 13 | 4 | 0.109 | 0.007 | 222,570,240 | 0 | 0 | 0.129 | plain |
| 60 | 88 | <code>J????KMMEa?</code> | 12 | 4 | 0.109 | 0.011 | 16,388,640 | 0 | 350 | 0.115 | plain |
| 61 | 72 | <code>J???X?PPKo?</code> | 11 | 1 | 0.110 | 0.009 | 11,235,840 | 0 | 0 | 0.097 | plain |
| 62 | 45 | <code>J???WgGKM&#64;?</code> | 11 | 2 | 0.110 | 0.023 | 6,560,880 | 0 | 0 | 0.074 | plain |
| 63 | 169 | <code>J??GhR?KE?&#95;</code> | 12 | 4 | 0.110 | 0.033 | 52,234,080 | 0 | 0 | 0.072 | plain |
| 64 | 36 | <code>J????KQIMW?</code> | 11 | 2 | 0.119 | 0.022 | 4,874,400 | 0 | 0 | 0.082 | plain |
| 65 | 26 | <code>J???W&#95;&#96;PKQ?</code> | 11 | 2 | 0.119 | 0.025 | 4,000,800 | 0 | 0 | 0.074 | plain |
| 66 | 38 | <code>J????CTJES?</code> | 11 | 2 | 0.119 | 0.016 | 4,934,880 | 0 | 18 | 0.074 | plain |
| 67 | 98 | <code>J??G&#95;KwOT?&#95;</code> | 12 | 2 | 0.120 | 0.017 | 22,476,840 | 0 | 0 | 0.095 | plain |
| 68 | 74 | <code>J???H?JTCo?</code> | 11 | 1 | 0.123 | 0.013 | 11,369,280 | 0 | 0 | 0.090 | plain |
| 69 | 35 | <code>J????KQJEP?</code> | 11 | 2 | 0.124 | 0.018 | 4,862,880 | 0 | 350 | 0.094 | plain |
| 70 | 67 | <code>J??G&#95;KWWLA?</code> | 12 | 4 | 0.124 | 0.052 | 11,244,480 | 0 | 0 | 0.055 | plain |
| 71 | 71 | <code>J???X?TQC&#95;&#95;</code> | 11 | 1 | 0.127 | 0.016 | 11,234,880 | 0 | 0 | 0.089 | plain |
| 72 | 168 | <code>J??PAQ?Bb&#96;?</code> | 12 | 2 | 0.128 | 0.020 | 49,977,240 | 0 | 0 | 0.114 | plain |
| 73 | 70 | <code>J??G&#96;?BPKo?</code> | 11 | 1 | 0.129 | 0.024 | 11,225,040 | 0 | 0 | 0.088 | plain |
| 74 | 243 | <code>J???GPoKuW?</code> | 13 | 4 | 0.132 | 0.009 | 106,476,120 | 0 | 0 | 0.132 | plain |
| 75 | 181 | <code>J???KOYXB&#95;?</code> | 12 | 2 | 0.133 | 0.017 | 55,279,680 | 0 | 0 | 0.101 | plain |
| 76 | 43 | <code>JG??GSSEC&#64;&#95;</code> | 11 | 4 | 0.134 | 0.032 | 6,001,200 | 0 | 0 | 0.072 | plain |
| 77 | 53 | <code>J????CLFFc?</code> | 12 | 12 | 0.138 | 0.026 | 7,315,560 | 0 | 3,469 | 0.143 | plain |
| 78 | 296 | <code>J???GtciE&#95;?</code> | 13 | 4 | 0.138 | 0.022 | 221,604,720 | 0 | 0 | 0.126 | plain |
| 79 | 34 | <code>J????KWIeH?</code> | 11 | 2 | 0.140 | 0.033 | 4,861,440 | 0 | 0 | 0.080 | plain |
| 80 | 80 | <code>J???Wh&#95;IC&#95;&#95;</code> | 11 | 1 | 0.140 | 0.029 | 14,494,080 | 0 | 0 | 0.088 | plain |
| 81 | 68 | <code>J??Gh?HOK&#95;&#95;</code> | 11 | 1 | 0.140 | 0.025 | 11,103,120 | 0 | 0 | 0.117 | plain |
| 82 | 157 | <code>J??H&#95;ggOKA&#95;</code> | 12 | 2 | 0.146 | 0.032 | 47,726,880 | 0 | 0 | 0.162 | plain |
| 83 | 205 | <code>J??OR?aRC&#96;?</code> | 12 | 1 | 0.151 | 0.014 | 72,680,160 | 0 | 0 | 0.118 | plain |
| 84 | 31 | <code>J???GSOHMP?</code> | 11 | 2 | 0.154 | 0.035 | 4,801,920 | 0 | 6,590 | 0.212 | plain |
| 85 | 66 | <code>J&#95;???CDM&#96;w?</code> | 12 | 24 | 0.155 | 0.048 | 10,594,800 | 0 | 0 | 0.112 | plain |
| 86 | 123 | <code>J??G&#96;?BPLo?</code> | 12 | 2 | 0.158 | 0.028 | 32,922,840 | 0 | 0 | 0.105 | plain |
| 87 | 87 | <code>J????&#91;UIE&#95;&#95;</code> | 12 | 4 | 0.159 | 0.036 | 16,370,640 | 0 | 58 | 0.093 | plain |
| 88 | 134 | <code>J??I?KoMCB?</code> | 12 | 2 | 0.160 | 0.029 | 37,452,480 | 0 | 0 | 0.133 | plain |
| 89 | 73 | <code>J???X?DSKo?</code> | 11 | 1 | 0.165 | 0.039 | 11,235,360 | 0 | 0 | 0.097 | plain |
| 90 | 17 | <code>J????KIDFO&#95;</code> | 11 | 6 | 0.168 | 0.060 | 1,904,160 | 0 | 3,843 | 0.127 | plain |
| 91 | 99 | <code>J????C&#91;JUc?</code> | 12 | 4 | 0.169 | 0.024 | 21,161,160 | 0 | 18 | 0.110 | plain |
| 92 | 136 | <code>J??I?CpLCQ?</code> | 12 | 2 | 0.170 | 0.025 | 37,469,280 | 0 | 0 | 0.148 | plain |
| 93 | 101 | <code>J???GOoStW?</code> | 12 | 4 | 0.171 | 0.049 | 21,629,040 | 0 | 0 | 0.079 | plain |
| 94 | 172 | <code>J???GSTYD&#95;?</code> | 12 | 2 | 0.172 | 0.023 | 52,583,280 | 0 | 0 | 0.139 | plain |
| 95 | 202 | <code>J?CaC?IDJA?</code> | 12 | 2 | 0.173 | 0.045 | 71,076,240 | 0 | 0 | 0.116 | plain |
| 96 | 138 | <code>J??A?K&#91;MDA?</code> | 12 | 2 | 0.175 | 0.035 | 38,276,400 | 0 | 0 | 0.114 | plain |
| 97 | 69 | <code>J???GOrrF&#95;?</code> | 14 | 16 | 0.176 | 0.032 | 11,484,840 | 0 | 0 | 0.105 | plain |
| 98 | 89 | <code>J????KMKUo?</code> | 12 | 4 | 0.176 | 0.035 | 16,445,520 | 0 | 300 | 0.099 | plain |
| 99 | 209 | <code>J???Oh&#95;&#96;bo?</code> | 12 | 2 | 0.177 | 0.025 | 80,728,320 | 0 | 0 | 0.145 | plain |
| 100 | 112 | <code>J???GSso&#64;o&#95;</code> | 12 | 4 | 0.178 | 0.026 | 29,806,440 | 0 | 0 | 0.161 | plain |
| 101 | 24 | <code>J???GSSGEo&#95;</code> | 11 | 4 | 0.179 | 0.044 | 3,693,960 | 0 | 180 | 0.080 | plain |
| 102 | 77 | <code>J???Og&#95;Pcp?</code> | 11 | 1 | 0.179 | 0.029 | 12,942,240 | 0 | 0 | 0.106 | plain |
| 103 | 220 | <code>J??PIQGSD?&#95;</code> | 12 | 2 | 0.180 | 0.044 | 90,130,320 | 0 | 0 | 0.118 | plain |
| 104 | 173 | <code>J??G&#95;KWwNA?</code> | 14 | 24 | 0.181 | 0.033 | 54,158,520 | 0 | 502 | 0.143 | plain |
| 105 | 208 | <code>J???Wh&#95;aB&#95;&#95;</code> | 12 | 2 | 0.184 | 0.029 | 79,847,520 | 0 | 324 | 0.244 | plain |
| 106 | 85 | <code>J???GoYGUG&#95;</code> | 12 | 4 | 0.184 | 0.040 | 15,991,800 | 0 | 4,026 | 0.195 | plain |
| 107 | 19 | <code>J????CDEfW?</code> | 11 | 6 | 0.186 | 0.051 | 1,928,160 | 0 | 4,381 | 0.154 | plain |
| 108 | 155 | <code>J???WggSLA?</code> | 12 | 2 | 0.188 | 0.060 | 47,665,920 | 0 | 0 | 0.128 | plain |
| 109 | 125 | <code>J???GOR&#91;DW?</code> | 12 | 2 | 0.188 | 0.036 | 33,764,160 | 0 | 0 | 0.117 | plain |
| 110 | 226 | <code>J??G&#96;B?Pto?</code> | 13 | 12 | 0.189 | 0.070 | 97,511,560 | 0 | 0 | 0.086 | plain |
| 111 | 91 | <code>J???Ww&#95;Ok&#96;?</code> | 12 | 2 | 0.189 | 0.028 | 22,114,320 | 0 | 0 | 0.139 | plain |
| 112 | 56 | <code>J???G&#95;bQSW?</code> | 11 | 1 | 0.192 | 0.043 | 8,123,040 | 0 | 0 | 0.105 | plain |
| 113 | 129 | <code>J??Gb?EWKq?</code> | 13 | 4 | 0.192 | 0.040 | 36,363,600 | 0 | 324 | 0.140 | plain |
| 114 | 156 | <code>J???WGwSTA?</code> | 12 | 2 | 0.194 | 0.049 | 47,655,120 | 0 | 0 | 0.152 | plain |
| 115 | 191 | <code>J???GoIHN&#95;?</code> | 12 | 2 | 0.195 | 0.021 | 62,400,240 | 0 | 0 | 0.187 | plain |
| 116 | 160 | <code>J?CaA?LKcE?</code> | 13 | 4 | 0.195 | 0.049 | 48,518,760 | 0 | 0 | 0.124 | plain |
| 117 | 140 | <code>J?CaC?BBJ&#95;?</code> | 12 | 2 | 0.201 | 0.049 | 38,996,880 | 0 | 0 | 0.086 | plain |
| 118 | 126 | <code>J???WgbQC&#95;&#95;</code> | 12 | 2 | 0.201 | 0.034 | 34,538,880 | 0 | 0 | 0.143 | plain |
| 119 | 137 | <code>J??A?WqFDA?</code> | 12 | 2 | 0.205 | 0.040 | 38,289,120 | 0 | 0 | 0.115 | plain |
| 120 | 325 | <code>J???Xb?p&#64;p?</code> | 13 | 4 | 0.207 | 0.026 | 317,956,080 | 0 | 324 | 0.291 | plain |
| 121 | 128 | <code>J&#95;?GgOOGXB?</code> | 12 | 8 | 0.208 | 0.051 | 34,300,440 | 0 | 0 | 0.166 | plain |
| 122 | 15 | <code>J????CDMeW?</code> | 11 | 8 | 0.208 | 0.080 | 1,418,040 | 0 | 2,666 | 0.096 | plain |
| 123 | 431 | <code>J?Ca?SSgMA?</code> | 13 | 2 | 0.209 | 0.018 | 699,596,400 | 0 | 0 | 0.263 | plain |
| 124 | 139 | <code>J??A?cLJD&#95;?</code> | 12 | 2 | 0.212 | 0.064 | 38,305,920 | 0 | 0 | 0.127 | plain |
| 125 | 42 | <code>JG???CDEcw?</code> | 11 | 4 | 0.214 | 0.071 | 5,736,240 | 0 | 0 | 0.094 | plain |
| 126 | 78 | <code>J???GS&#95;TCp?</code> | 11 | 1 | 0.215 | 0.036 | 12,954,720 | 0 | 0 | 0.137 | plain |
| 127 | 13 | <code>J????KILEO&#95;</code> | 11 | 8 | 0.216 | 0.113 | 1,396,800 | 0 | 2,156 | 0.071 | plain |
| 128 | 93 | <code>J???WW&#96;SKc?</code> | 12 | 2 | 0.216 | 0.046 | 22,124,160 | 0 | 0 | 0.137 | plain |
| 129 | 179 | <code>J????KwFfA?</code> | 13 | 8 | 0.219 | 0.045 | 54,279,720 | 0 | 58 | 0.153 | plain |
| 130 | 195 | <code>J???GSsUF??</code> | 12 | 2 | 0.222 | 0.047 | 67,126,080 | 0 | 0 | 0.126 | plain |
| 131 | 196 | <code>J??Gj?gSC&#64;&#95;</code> | 12 | 2 | 0.225 | 0.086 | 67,388,640 | 0 | 0 | 0.142 | plain |
| 132 | 365 | <code>J?Ca?SSgU&#64;?</code> | 13 | 2 | 0.228 | 0.037 | 445,181,280 | 0 | 0 | 0.213 | plain |
| 133 | 95 | <code>J????KWMeH?</code> | 12 | 4 | 0.229 | 0.045 | 20,761,560 | 0 | 0 | 0.171 | plain |
| 134 | 270 | <code>J??G&#96;DOXCP?</code> | 12 | 1 | 0.231 | 0.043 | 134,528,160 | 0 | 0 | 0.201 | plain |
| 135 | 324 | <code>J?H?&#95;CLcV??</code> | 13 | 2 | 0.234 | 0.029 | 306,702,720 | 0 | 0 | 0.211 | plain |
| 136 | 197 | <code>J??Gl?&#95;QI&#96;?</code> | 12 | 2 | 0.234 | 0.062 | 67,868,400 | 0 | 0 | 0.161 | plain |
| 137 | 165 | <code>J???I?JLDo?</code> | 12 | 2 | 0.237 | 0.048 | 48,679,200 | 0 | 0 | 0.182 | plain |
| 138 | 354 | <code>J??GH&#96;QWcQ?</code> | 13 | 2 | 0.239 | 0.033 | 430,062,480 | 0 | 0 | 0.328 | plain |
| 139 | 309 | <code>J??G&#96;DDiE&#95;?</code> | 13 | 2 | 0.240 | 0.053 | 253,392,480 | 0 | 0 | 0.163 | plain |
| 140 | 149 | <code>J??GG&#95;bOso?</code> | 12 | 2 | 0.242 | 0.075 | 46,217,640 | 0 | 0 | 0.212 | plain |
| 141 | 366 | <code>J?Ca?EDaR&#95;?</code> | 13 | 2 | 0.243 | 0.036 | 445,111,440 | 0 | 0 | 0.229 | plain |
| 142 | 193 | <code>J???GUOXBo?</code> | 12 | 2 | 0.246 | 0.065 | 65,349,120 | 0 | 0 | 0.205 | plain |
| 143 | 116 | <code>J???Go&#96;Okw?</code> | 12 | 2 | 0.247 | 0.055 | 31,741,200 | 0 | 0 | 0.188 | plain |
| 144 | 151 | <code>J???GSSwBo?</code> | 12 | 4 | 0.247 | 0.064 | 46,727,160 | 0 | 0 | 0.136 | plain |
| 145 | 86 | <code>J???GoWGmI?</code> | 12 | 4 | 0.250 | 0.070 | 16,002,960 | 0 | 165 | 0.108 | plain |
| 146 | 111 | <code>J??G&#95;L&#95;&#95;Zo?</code> | 13 | 4 | 0.251 | 0.066 | 34,303,800 | 0 | 0 | 0.123 | plain |
| 147 | 241 | <code>J???Goi&#91;EG?</code> | 12 | 1 | 0.251 | 0.061 | 108,754,560 | 0 | 0 | 0.171 | plain |
| 148 | 105 | <code>J???O&#95;c&#64;vo?</code> | 12 | 4 | 0.252 | 0.070 | 22,427,160 | 0 | 360 | 0.168 | plain |
| 149 | 355 | <code>J??G&#64;dQXCS?</code> | 13 | 2 | 0.256 | 0.045 | 430,100,640 | 0 | 0 | 0.493 | plain |
| 150 | 122 | <code>J????WbScw?</code> | 12 | 2 | 0.256 | 0.052 | 32,522,400 | 0 | 18 | 0.209 | plain |
| 151 | 203 | <code>J???GSsSTO?</code> | 12 | 1 | 0.257 | 0.052 | 71,757,600 | 0 | 0 | 0.186 | plain |
| 152 | 266 | <code>J??C?W&#91;&#91;BE?</code> | 13 | 4 | 0.258 | 0.057 | 130,478,160 | 0 | 162 | 0.256 | plain |
| 153 | 145 | <code>J???GSWG&#93;g?</code> | 12 | 2 | 0.260 | 0.030 | 44,437,680 | 0 | 0 | 0.182 | plain |
| 154 | 163 | <code>J???I?Yh&#64;q?</code> | 12 | 2 | 0.261 | 0.066 | 48,358,560 | 0 | 0 | 0.197 | plain |
| 155 | 268 | <code>J??C?WpRBc?</code> | 13 | 4 | 0.267 | 0.041 | 131,209,320 | 0 | 0 | 0.175 | plain |
| 156 | 212 | <code>J????KwMeH?</code> | 13 | 12 | 0.270 | 0.092 | 82,830,480 | 0 | 13,171 | 0.692 | plain |
| 157 | 100 | <code>J????CLNEc?</code> | 12 | 4 | 0.271 | 0.048 | 21,168,000 | 0 | 12,179 | 0.396 | plain |
| 158 | 161 | <code>J???Y?DKLo?</code> | 12 | 2 | 0.272 | 0.044 | 47,923,920 | 0 | 0 | 0.192 | plain |
| 159 | 349 | <code>J???OgewEo?</code> | 13 | 2 | 0.276 | 0.079 | 419,559,360 | 0 | 0 | 0.271 | plain |
| 160 | 113 | <code>J?A?Gp&#96;EbC?</code> | 13 | 8 | 0.279 | 0.123 | 30,343,380 | 0 | 0 | 0.090 | plain |
| 161 | 449 | <code>J??G&#96;LEeF??</code> | 14 | 8 | 0.279 | 0.086 | 765,779,340 | 0 | 0 | 0.286 | plain |
| 162 | 231 | <code>J??G&#95;KhSD?&#95;</code> | 12 | 1 | 0.290 | 0.050 | 103,487,760 | 0 | 0 | 0.221 | plain |
| 163 | 121 | <code>J??G&#96;?FQD&#95;&#95;</code> | 12 | 2 | 0.290 | 0.150 | 32,786,040 | 0 | 324 | 0.142 | plain |
| 164 | 124 | <code>J??G&#95;&#95;bPSS?</code> | 12 | 2 | 0.291 | 0.084 | 33,803,040 | 0 | 0 | 0.200 | plain |
| 165 | 166 | <code>J???I?YMDI?</code> | 12 | 2 | 0.292 | 0.126 | 48,758,160 | 0 | 0 | 0.142 | plain |
| 166 | 76 | <code>J???Wg&#95;QC&#96;&#95;</code> | 11 | 1 | 0.292 | 0.104 | 12,797,280 | 0 | 324 | 0.165 | plain |
| 167 | 211 | <code>J???GSopBo?</code> | 12 | 2 | 0.295 | 0.156 | 80,801,280 | 0 | 0 | 0.197 | plain |
| 168 | 315 | <code>J??GhR?o&#64;&#96;&#95;</code> | 13 | 8 | 0.296 | 0.141 | 289,209,120 | 0 | 0 | 0.317 | plain |
| 169 | 230 | <code>J??I?CTKTO?</code> | 12 | 1 | 0.300 | 0.059 | 101,062,080 | 0 | 0 | 0.291 | plain |
| 170 | 51 | <code>J????KWEfH?</code> | 12 | 12 | 0.301 | 0.114 | 7,182,600 | 0 | 7,220 | 0.216 | plain |
| 171 | 133 | <code>J???WWoO&#92;c?</code> | 13 | 4 | 0.301 | 0.054 | 41,831,280 | 0 | 327 | 0.227 | plain |
| 172 | 317 | <code>J??GGt&#95;&#91;CD?</code> | 13 | 2 | 0.302 | 0.045 | 301,434,240 | 0 | 0 | 0.319 | plain |
| 173 | 264 | <code>J???GcgRF&#95;?</code> | 12 | 1 | 0.303 | 0.058 | 129,377,280 | 0 | 0 | 0.301 | plain |
| 174 | 323 | <code>J???Wh&#96;eF??</code> | 13 | 2 | 0.305 | 0.049 | 305,109,360 | 0 | 0 | 0.203 | plain |
| 175 | 176 | <code>J???&#91;&#95;SWJO?</code> | 12 | 2 | 0.309 | 0.137 | 54,465,120 | 0 | 0 | 0.122 | plain |
| 176 | 171 | <code>J&#95;??W&#95;&#96;DHQ?</code> | 12 | 4 | 0.312 | 0.078 | 52,741,200 | 0 | 0 | 0.226 | plain |
| 177 | 236 | <code>J??Hc?SOZO?</code> | 12 | 1 | 0.313 | 0.087 | 104,477,760 | 0 | 0 | 0.191 | plain |
| 178 | 192 | <code>J???AEDM&#96;w?</code> | 13 | 12 | 0.316 | 0.143 | 63,682,560 | 0 | 0 | 0.213 | plain |
| 179 | 415 | <code>J??WPDA&#91;CB?</code> | 13 | 2 | 0.318 | 0.050 | 588,612,960 | 0 | 0 | 0.578 | plain |
| 180 | 135 | <code>J??I?KoKSP?</code> | 12 | 2 | 0.324 | 0.108 | 37,469,040 | 0 | 0 | 0.126 | plain |
| 181 | 321 | <code>J??GGSpof&#95;?</code> | 14 | 8 | 0.327 | 0.065 | 303,472,560 | 0 | 0 | 0.248 | plain |
| 182 | 83 | <code>J???X&#96;&#64;&#95;hw?</code> | 13 | 8 | 0.327 | 0.134 | 19,976,880 | 0 | 0 | 0.116 | plain |
| 183 | 84 | <code>J???GoYHEA&#95;</code> | 12 | 4 | 0.336 | 0.185 | 15,934,920 | 0 | 4,707 | 0.214 | plain |
| 184 | 272 | <code>J?CaK?GGY&#96;?</code> | 12 | 1 | 0.344 | 0.084 | 140,670,720 | 0 | 0 | 0.303 | plain |
| 185 | 199 | <code>J??G&#95;KgSLA?</code> | 12 | 1 | 0.346 | 0.075 | 70,092,720 | 0 | 0 | 0.185 | plain |
| 186 | 200 | <code>J??OOCkSTA?</code> | 12 | 1 | 0.347 | 0.086 | 70,097,040 | 0 | 0 | 0.220 | plain |
| 187 | 339 | <code>J&#64;U???FGqE?</code> | 13 | 4 | 0.357 | 0.073 | 386,540,520 | 0 | 0 | 0.604 | plain |
| 188 | 119 | <code>J????scPcp?</code> | 12 | 2 | 0.357 | 0.111 | 32,385,600 | 0 | 0 | 0.211 | plain |
| 189 | 147 | <code>J???GSWLEB?</code> | 12 | 2 | 0.358 | 0.107 | 45,666,240 | 0 | 1,095 | 0.337 | plain |
| 190 | 423 | <code>J??HaIGSLA?</code> | 13 | 2 | 0.361 | 0.079 | 636,358,080 | 0 | 0 | 0.273 | plain |
| 191 | 378 | <code>J??GhTOWC&#64;&#95;</code> | 13 | 2 | 0.362 | 0.064 | 470,365,920 | 0 | 0 | 0.280 | plain |
| 192 | 186 | <code>J???IECMHq?</code> | 13 | 12 | 0.364 | 0.144 | 61,725,120 | 0 | 163 | 0.255 | plain |
| 193 | 319 | <code>J??GISoKe&#64;?</code> | 13 | 2 | 0.365 | 0.080 | 301,647,840 | 0 | 0 | 0.312 | plain |
| 194 | 326 | <code>J???GpawCw?</code> | 13 | 4 | 0.368 | 0.096 | 323,550,000 | 0 | 0 | 0.179 | plain |
| 195 | 313 | <code>J??GGcQG&#94;O?</code> | 13 | 4 | 0.370 | 0.075 | 276,385,320 | 0 | 0 | 0.333 | plain |
| 196 | 239 | <code>J????LHLdo?</code> | 13 | 4 | 0.371 | 0.082 | 106,898,400 | 0 | 2,488 | 0.491 | plain |
| 197 | 235 | <code>J??I?goIcB?</code> | 12 | 1 | 0.381 | 0.071 | 102,106,320 | 0 | 0 | 0.239 | plain |
| 198 | 238 | <code>J???X&#96;CUD&#64;?</code> | 12 | 1 | 0.382 | 0.154 | 107,105,280 | 0 | 0 | 0.186 | plain |
| 199 | 404 | <code>J???X&#96;OXCR?</code> | 13 | 2 | 0.384 | 0.069 | 562,646,400 | 0 | 2,172 | 0.845 | plain |
| 200 | 223 | <code>J?C?HDCaB&#95;&#95;</code> | 12 | 2 | 0.386 | 0.161 | 93,570,240 | 0 | 0 | 0.240 | plain |
| 201 | 374 | <code>J??GGd&#96;YCc?</code> | 13 | 2 | 0.392 | 0.082 | 459,470,160 | 0 | 0 | 0.398 | plain |
| 202 | 190 | <code>J?Ci?CPGS&#64;&#95;</code> | 12 | 2 | 0.397 | 0.199 | 62,599,680 | 0 | 0 | 0.263 | plain |
| 203 | 256 | <code>J???OgaXCp?</code> | 12 | 1 | 0.397 | 0.090 | 124,012,320 | 0 | 0 | 0.408 | plain |
| 204 | 22 | <code>J????CTIeW?</code> | 11 | 4 | 0.399 | 0.343 | 2,468,160 | 0 | 600 | 0.057 | plain |
| 205 | 154 | <code>J???GoILF&#64;?</code> | 12 | 2 | 0.399 | 0.157 | 47,180,160 | 0 | 1,995 | 0.253 | plain |
| 206 | 185 | <code>J????KMMFa?</code> | 13 | 8 | 0.399 | 0.073 | 58,619,160 | 0 | 43,212 | 1.041 | plain |
| 207 | 167 | <code>J??H&#95;GHSLA?</code> | 12 | 2 | 0.402 | 0.179 | 51,009,360 | 0 | 0 | 0.208 | plain |
| 208 | 255 | <code>J??G&#96;?DQd&#96;?</code> | 12 | 1 | 0.404 | 0.056 | 123,891,120 | 0 | 1,006 | 0.393 | plain |
| 209 | 246 | <code>J????KM&#91;To?</code> | 13 | 4 | 0.404 | 0.069 | 108,638,640 | 0 | 4,002 | 0.464 | plain |
| 210 | 206 | <code>J???WgGKN&#64;?</code> | 12 | 2 | 0.406 | 0.126 | 75,498,000 | 0 | 5,208 | 0.522 | plain |
| 211 | 289 | <code>J???GSSwFo?</code> | 13 | 12 | 0.407 | 0.088 | 190,858,440 | 0 | 180 | 0.421 | plain |
| 212 | 244 | <code>J???GORZF&#95;?</code> | 13 | 4 | 0.407 | 0.144 | 106,514,280 | 0 | 0 | 0.245 | plain |
| 213 | 273 | <code>J??Hc?SQJA?</code> | 12 | 1 | 0.410 | 0.167 | 142,285,680 | 0 | 0 | 0.210 | plain |
| 214 | 162 | <code>J???I?wa&#96;i?</code> | 12 | 2 | 0.410 | 0.157 | 48,345,600 | 0 | 0 | 0.181 | plain |
| 215 | 225 | <code>J??GP&#95;qPSK?</code> | 13 | 2 | 0.416 | 0.115 | 106,129,680 | 0 | 0 | 0.355 | plain |
| 216 | 180 | <code>J????KXXdo?</code> | 13 | 8 | 0.425 | 0.259 | 54,667,800 | 0 | 6,039 | 0.293 | plain |
| 217 | 20 | <code>J???GSSIE&#64;&#95;</code> | 11 | 4 | 0.425 | 0.235 | 2,394,480 | 0 | 2,863 | 0.103 | plain |
| 218 | 346 | <code>J??GhOooMA?</code> | 13 | 4 | 0.430 | 0.153 | 413,777,760 | 0 | 0 | 0.206 | plain |
| 219 | 377 | <code>J???GtcYCc?</code> | 13 | 2 | 0.431 | 0.068 | 469,188,240 | 0 | 0 | 0.301 | plain |
| 220 | 227 | <code>J??Y?C&#96;IS&#96;?</code> | 12 | 1 | 0.437 | 0.097 | 99,536,640 | 0 | 0 | 0.384 | plain |
| 221 | 477 | <code>J????&#92;pbf&#95;?</code> | 15 | 72 | 0.441 | 0.086 | 943,535,880 | 0 | 13,523 | 0.666 | plain |
| 222 | 250 | <code>J???IABMPw?</code> | 13 | 6 | 0.459 | 0.126 | 123,832,800 | 0 | 15,911 | 0.709 | plain |
| 223 | 408 | <code>J???WGpoRo?</code> | 13 | 2 | 0.459 | 0.073 | 565,002,240 | 0 | 0 | 0.612 | plain |
| 224 | 302 | <code>J???GSwoRg?</code> | 13 | 2 | 0.459 | 0.112 | 235,617,120 | 0 | 0 | 0.304 | plain |
| 225 | 207 | <code>J??XO&#95;&#96;OKA&#95;</code> | 12 | 2 | 0.462 | 0.130 | 76,322,400 | 0 | 0 | 0.286 | plain |
| 226 | 224 | <code>J??GIOpKeC?</code> | 13 | 2 | 0.471 | 0.201 | 96,185,280 | 0 | 0 | 0.220 | plain |
| 227 | 249 | <code>J???GOR&#91;FW?</code> | 13 | 4 | 0.472 | 0.106 | 115,322,760 | 0 | 2,520 | 0.508 | plain |
| 228 | 216 | <code>J????C&#92;NFC?</code> | 13 | 12 | 0.472 | 0.123 | 84,678,960 | 0 | 16,680 | 0.538 | plain |
| 229 | 513 | <code>J???Gr&#95;Wsw?</code> | 14 | 4 | 0.472 | 0.101 | 1,409,240,160 | 0 | 162 | 0.574 | plain |
| 230 | 475 | <code>J???GSTyF&#95;?</code> | 14 | 12 | 0.479 | 0.202 | 930,805,680 | 0 | 0 | 0.396 | plain |
| 231 | 232 | <code>J?C?GCdQT&#95;?</code> | 12 | 1 | 0.486 | 0.152 | 103,533,360 | 0 | 0 | 0.289 | plain |
| 232 | 308 | <code>J???GWqOto?</code> | 13 | 2 | 0.488 | 0.160 | 240,459,120 | 0 | 0 | 0.378 | plain |
| 233 | 263 | <code>J???WGpSTO?</code> | 12 | 1 | 0.490 | 0.113 | 128,744,160 | 0 | 0 | 0.311 | plain |
| 234 | 351 | <code>J??G&#95;L&#95;aJa?</code> | 13 | 2 | 0.494 | 0.099 | 429,668,160 | 0 | 997 | 0.612 | plain |
| 235 | 198 | <code>J???GWbSco?</code> | 12 | 1 | 0.496 | 0.180 | 69,127,680 | 0 | 0 | 0.323 | plain |
| 236 | 218 | <code>J???GS&#96;TCp?</code> | 12 | 1 | 0.502 | 0.076 | 88,118,400 | 0 | 4,446 | 0.606 | plain |
| 237 | 258 | <code>J??GgO&#96;SLA?</code> | 12 | 1 | 0.502 | 0.151 | 127,242,480 | 0 | 0 | 0.413 | plain |
| 238 | 581 | <code>J??G&#96;TSgeG?</code> | 14 | 2 | 0.505 | 0.079 | 3,078,918,000 | 0 | 0 | 0.539 | plain |
| 239 | 466 | <code>J??G&#96;HIWca?</code> | 13 | 1 | 0.508 | 0.071 | 823,032,960 | 0 | 0 | 0.538 | plain |
| 240 | 164 | <code>J???I?JMDg?</code> | 12 | 2 | 0.510 | 0.158 | 48,666,240 | 0 | 0 | 0.169 | plain |
| 241 | 94 | <code>J????KYMEG&#95;</code> | 12 | 4 | 0.513 | 0.212 | 20,694,240 | 0 | 13,672 | 0.411 | plain |
| 242 | 178 | <code>J??GgO&#96;OS&#96;&#95;</code> | 12 | 2 | 0.514 | 0.181 | 54,964,920 | 0 | 3,516 | 0.629 | plain |
| 243 | 222 | <code>J???OgEWLo?</code> | 12 | 1 | 0.515 | 0.217 | 90,889,440 | 0 | 0 | 0.298 | plain |
| 244 | 115 | <code>J???GoaPSp?</code> | 12 | 2 | 0.520 | 0.226 | 31,627,440 | 0 | 327 | 0.230 | plain |
| 245 | 96 | <code>J????KYHEo&#95;</code> | 12 | 4 | 0.521 | 0.222 | 21,301,920 | 0 | 27,034 | 0.792 | plain |
| 246 | 142 | <code>J????CdUcw?</code> | 12 | 2 | 0.525 | 0.139 | 41,980,320 | 0 | 9,820 | 0.577 | plain |
| 247 | 248 | <code>J???WY&#64;&#91;Jc?</code> | 14 | 12 | 0.526 | 0.162 | 134,106,120 | 0 | 7,368 | 0.517 | plain |
| 248 | 159 | <code>J???Y?oLCR?</code> | 12 | 2 | 0.532 | 0.225 | 47,886,720 | 0 | 324 | 0.222 | plain |
| 249 | 322 | <code>J&#64;O?CMEEbG?</code> | 14 | 8 | 0.532 | 0.247 | 301,846,920 | 0 | 0 | 0.252 | plain |
| 250 | 340 | <code>J???GSotFO?</code> | 13 | 4 | 0.533 | 0.151 | 386,830,320 | 0 | 0 | 0.591 | plain |
| 251 | 278 | <code>J?G?iI?EB&#64;&#95;</code> | 12 | 1 | 0.533 | 0.132 | 162,133,200 | 0 | 988 | 0.502 | plain |
| 252 | 153 | <code>J???Y?o&#96;Hq?</code> | 12 | 2 | 0.546 | 0.271 | 47,586,480 | 0 | 0 | 0.200 | plain |
| 253 | 120 | <code>J????&#91;aSKw?</code> | 12 | 2 | 0.549 | 0.179 | 32,499,360 | 0 | 0 | 0.195 | plain |
| 254 | 290 | <code>J??GHpA&#95;&#96;&#96;&#95;</code> | 13 | 4 | 0.559 | 0.253 | 190,470,960 | 0 | 1,758 | 0.711 | plain |
| 255 | 369 | <code>J???GSw&#91;EI?</code> | 13 | 2 | 0.561 | 0.100 | 444,582,480 | 0 | 483 | 0.441 | plain |
| 256 | 251 | <code>J??Gi?&#64;IL&#96;?</code> | 12 | 1 | 0.562 | 0.153 | 120,190,080 | 0 | 17,528 | 1.029 | plain |
| 257 | 362 | <code>J???GoipF&#95;?</code> | 13 | 2 | 0.562 | 0.187 | 443,548,560 | 0 | 0 | 0.375 | plain |
| 258 | 343 | <code>J??G&#95;D&#96;&#96;Ro?</code> | 13 | 2 | 0.563 | 0.169 | 407,419,680 | 0 | 0 | 0.416 | plain |
| 259 | 293 | <code>J???GSTIf&#95;?</code> | 13 | 4 | 0.566 | 0.179 | 194,987,040 | 0 | 0 | 0.266 | plain |
| 260 | 507 | <code>J??HaADcRO?</code> | 13 | 1 | 0.569 | 0.208 | 1,271,862,240 | 0 | 0 | 0.605 | plain |
| 261 | 388 | <code>J??H&#95;&#96;DoTO?</code> | 13 | 1 | 0.578 | 0.268 | 508,353,120 | 0 | 0 | 0.302 | plain |
| 262 | 132 | <code>J???WWpOd&#95;&#95;</code> | 13 | 4 | 0.582 | 0.321 | 41,791,680 | 0 | 7,736 | 0.377 | plain |
| 263 | 582 | <code>J?CG&#96;DDgeG?</code> | 14 | 2 | 0.583 | 0.209 | 3,080,934,240 | 0 | 0 | 0.761 | plain |
| 264 | 146 | <code>J??W?ObOsc?</code> | 12 | 2 | 0.584 | 0.237 | 45,522,120 | 0 | 0 | 0.318 | plain |
| 265 | 384 | <code>J??GGoqWeA?</code> | 13 | 1 | 0.586 | 0.154 | 507,076,320 | 0 | 0 | 0.448 | plain |
| 266 | 269 | <code>J???PgwPcK?</code> | 13 | 4 | 0.589 | 0.353 | 131,241,600 | 0 | 0 | 0.283 | plain |
| 267 | 435 | <code>J??GOkUYD&#95;?</code> | 14 | 8 | 0.594 | 0.210 | 766,103,640 | 0 | 0 | 0.961 | plain |
| 268 | 364 | <code>J?CaC?HDf&#64;?</code> | 13 | 2 | 0.594 | 0.280 | 444,886,080 | 0 | 988 | 0.382 | plain |
| 269 | 360 | <code>J???GToeBI?</code> | 13 | 2 | 0.598 | 0.193 | 439,680,720 | 0 | 0 | 0.585 | plain |
| 270 | 295 | <code>J??GOkeSD?&#95;</code> | 13 | 4 | 0.598 | 0.193 | 212,676,720 | 0 | 0 | 0.283 | plain |
| 271 | 409 | <code>J?C??&#91;ePd&#95;?</code> | 13 | 2 | 0.602 | 0.141 | 571,880,400 | 0 | 0 | 0.912 | plain |
| 272 | 210 | <code>J????K&#93;&#93;FA?</code> | 14 | 8 | 0.608 | 0.099 | 84,738,420 | 0 | 4,762 | 0.574 | plain |
| 273 | 158 | <code>J???Y?DMD&#96;?</code> | 12 | 2 | 0.612 | 0.263 | 47,795,040 | 0 | 2,645 | 0.333 | plain |
| 274 | 413 | <code>J???rC&#91;hEG?</code> | 14 | 4 | 0.612 | 0.180 | 595,367,040 | 0 | 0 | 0.423 | plain |
| 275 | 117 | <code>J??Gg?hKUA?</code> | 12 | 4 | 0.616 | 0.243 | 30,933,600 | 0 | 0 | 0.155 | plain |
| 276 | 539 | <code>J???WWRXF&#95;?</code> | 14 | 4 | 0.617 | 0.096 | 1,577,937,600 | 0 | 0 | 0.609 | plain |
| 277 | 114 | <code>J???Gs&#95;PKp?</code> | 12 | 2 | 0.619 | 0.243 | 31,618,080 | 0 | 15,086 | 0.512 | plain |
| 278 | 233 | <code>J??OOCLWT&#95;?</code> | 12 | 1 | 0.625 | 0.175 | 103,530,720 | 0 | 0 | 0.271 | plain |
| 279 | 97 | <code>J????KWGmw?</code> | 12 | 4 | 0.628 | 0.290 | 21,369,240 | 0 | 204 | 0.312 | plain |
| 280 | 280 | <code>J??XS?OOZ&#64;?</code> | 12 | 1 | 0.630 | 0.293 | 167,138,880 | 0 | 0 | 0.333 | plain |
| 281 | 311 | <code>J??GhOoOkI?</code> | 13 | 2 | 0.632 | 0.170 | 262,653,840 | 0 | 0 | 0.382 | plain |
| 282 | 523 | <code>J???xXKKE?&#95;</code> | 14 | 4 | 0.636 | 0.204 | 1,536,010,920 | 0 | 0 | 0.830 | plain |
| 283 | 463 | <code>J??G?kqYEC?</code> | 13 | 1 | 0.637 | 0.123 | 821,783,040 | 0 | 0 | 0.854 | plain |
| 284 | 400 | <code>J?K??KUPdA?</code> | 13 | 2 | 0.645 | 0.159 | 563,363,280 | 0 | 0 | 1.430 | plain |
| 285 | 403 | <code>J???OgE&#93;F&#64;?</code> | 13 | 2 | 0.650 | 0.155 | 560,590,320 | 0 | 4,276 | 1.419 | plain |
| 286 | 425 | <code>J&#64;?M?GHSLA?</code> | 13 | 2 | 0.654 | 0.278 | 636,884,160 | 0 | 0 | 0.446 | plain |
| 287 | 421 | <code>J???WWRJF&#95;?</code> | 14 | 16 | 0.656 | 0.290 | 601,903,200 | 0 | 0 | 0.366 | plain |
| 288 | 541 | <code>J?CaHA&#64;QKa?</code> | 13 | 1 | 0.656 | 0.132 | 1,657,393,440 | 0 | 0 | 0.903 | plain |
| 289 | 307 | <code>J???&#95;&#91;kOd&#95;&#95;</code> | 13 | 2 | 0.659 | 0.165 | 240,070,080 | 0 | 594 | 0.537 | plain |
| 290 | 373 | <code>J????YB&#91;bw?</code> | 14 | 12 | 0.663 | 0.139 | 463,970,760 | 0 | 19,129 | 2.263 | plain |
| 291 | 194 | <code>J??G&#95;gaOsP?</code> | 12 | 1 | 0.667 | 0.343 | 67,580,640 | 0 | 0 | 0.370 | plain |
| 292 | 267 | <code>J??C?KXXBo?</code> | 13 | 4 | 0.678 | 0.225 | 130,770,360 | 0 | 0 | 0.211 | plain |
| 293 | 306 | <code>J??G&#95;STWdG?</code> | 13 | 2 | 0.685 | 0.253 | 252,158,160 | 0 | 0 | 0.495 | plain |
| 294 | 347 | <code>J?Cm?&#95;&#95;O&#91;B?</code> | 13 | 4 | 0.689 | 0.459 | 414,839,760 | 0 | 0 | 0.342 | plain |
| 295 | 546 | <code>J??G&#95;GJwV&#95;?</code> | 14 | 6 | 0.690 | 0.217 | 1,814,077,200 | 0 | 22,971 | 1.552 | plain |
| 296 | 594 | <code>J???XbCoPo&#95;</code> | 14 | 4 | 0.691 | 0.177 | 3,734,409,720 | 0 | 324,896 | 8.240 | plain |
| 297 | 375 | <code>J??GAKqMEC?</code> | 13 | 2 | 0.691 | 0.222 | 459,486,960 | 0 | 0 | 0.514 | plain |
| 298 | 359 | <code>J??G&#95;GJWV&#95;?</code> | 13 | 2 | 0.696 | 0.193 | 435,022,560 | 0 | 0 | 0.394 | plain |
| 299 | 320 | <code>J??GGSp&#91;EC?</code> | 13 | 2 | 0.705 | 0.201 | 301,650,480 | 0 | 0 | 0.360 | plain |
| 300 | 370 | <code>J???GSTYF&#95;?</code> | 13 | 2 | 0.710 | 0.197 | 444,818,880 | 0 | 0 | 0.386 | plain |
| 301 | 550 | <code>J???Wwkof&#95;?</code> | 15 | 8 | 0.712 | 0.205 | 1,925,235,420 | 0 | 0 | 0.708 | plain |
| 302 | 261 | <code>J??G&#95;CdWSo?</code> | 12 | 1 | 0.713 | 0.348 | 128,624,400 | 0 | 0 | 0.280 | plain |
| 303 | 262 | <code>J???W&#95;dWSo?</code> | 12 | 1 | 0.714 | 0.385 | 128,744,640 | 0 | 0 | 0.319 | plain |
| 304 | 361 | <code>J???Gsi&#91;EG?</code> | 13 | 2 | 0.725 | 0.401 | 440,145,600 | 0 | 0 | 0.333 | plain |
| 305 | 407 | <code>J???Wh&#96;cBO&#95;</code> | 13 | 2 | 0.732 | 0.250 | 564,641,520 | 0 | 324 | 0.615 | plain |
| 306 | 385 | <code>J??GGcqYEA?</code> | 13 | 1 | 0.738 | 0.191 | 507,125,280 | 0 | 0 | 0.552 | plain |
| 307 | 184 | <code>J???GT?LDp?</code> | 12 | 2 | 0.740 | 0.218 | 59,378,400 | 0 | 2,520 | 0.623 | plain |
| 308 | 110 | <code>J??GgOOG&#93;B?</code> | 12 | 4 | 0.746 | 0.263 | 28,299,240 | 0 | 14,073 | 0.576 | plain |
| 309 | 187 | <code>J????KXHfo?</code> | 13 | 8 | 0.766 | 0.196 | 58,998,960 | 0 | 9,580 | 0.455 | plain |
| 310 | 372 | <code>J?A?OchSbG?</code> | 13 | 2 | 0.778 | 0.277 | 449,773,560 | 0 | 0 | 0.368 | plain |
| 311 | 213 | <code>J????C&#123;RTc?</code> | 13 | 8 | 0.789 | 0.291 | 84,066,840 | 0 | 8,620 | 0.498 | plain |
| 312 | 303 | <code>J??Gb?e&#95;Qo&#95;</code> | 13 | 2 | 0.795 | 0.231 | 236,045,520 | 0 | 2,172 | 0.454 | plain |
| 313 | 287 | <code>J???GSsMEA&#95;</code> | 13 | 4 | 0.795 | 0.201 | 188,524,680 | 0 | 113,836 | 2.541 | plain |
| 314 | 245 | <code>J????KwUTK?</code> | 13 | 4 | 0.798 | 0.283 | 108,622,080 | 0 | 18 | 0.290 | plain |
| 315 | 625 | <code>J??G?kqofO?</code> | 14 | 2 | 0.805 | 0.193 | 5,142,308,880 | 0 | 0 | 1.218 | plain |
| 316 | 304 | <code>J???X&#95;&#91;OTC&#95;</code> | 13 | 2 | 0.811 | 0.202 | 238,632,960 | 0 | 33,954 | 1.362 | plain |
| 317 | 394 | <code>J???Gp&#95;Ych?</code> | 13 | 2 | 0.812 | 0.270 | 539,628,720 | 0 | 324 | 0.672 | plain |
| 318 | 292 | <code>J???K?YXRo?</code> | 13 | 4 | 0.829 | 0.410 | 195,459,480 | 0 | 0 | 0.417 | plain |
| 319 | 130 | <code>J??G&#95;KWWNA?</code> | 13 | 4 | 0.834 | 0.558 | 36,385,920 | 0 | 1,066 | 0.168 | plain |
| 320 | 103 | <code>J????CLKew?</code> | 12 | 4 | 0.841 | 0.285 | 21,718,800 | 0 | 26,821 | 0.771 | plain |
| 321 | 237 | <code>J????&#92;AND&#96;?</code> | 13 | 4 | 0.870 | 0.293 | 106,145,280 | 0 | 452 | 0.500 | plain |
| 322 | 630 | <code>J?CHAMEKE?&#95;</code> | 14 | 2 | 0.873 | 0.212 | 5,430,231,960 | 0 | 0 | 0.998 | plain |
| 323 | 429 | <code>J?Ce?GHSLA?</code> | 13 | 2 | 0.878 | 0.411 | 689,962,560 | 0 | 0 | 0.465 | plain |
| 324 | 144 | <code>J???W&#95;SIUB?</code> | 12 | 2 | 0.885 | 0.356 | 44,977,200 | 0 | 36,422 | 1.013 | plain |
| 325 | 183 | <code>J???GT?LLo?</code> | 12 | 2 | 0.887 | 0.389 | 57,888,720 | 0 | 0 | 0.448 | plain |
| 326 | 444 | <code>J???W&#96;&#96;dBQ?</code> | 13 | 2 | 0.888 | 0.306 | 769,162,080 | 0 | 0 | 0.956 | plain |
| 327 | 217 | <code>J???Go&#96;Qch?</code> | 12 | 1 | 0.890 | 0.431 | 88,093,920 | 0 | 2,220 | 0.586 | plain |
| 328 | 614 | <code>J?C??&#91;e&#91;EK?</code> | 14 | 2 | 0.898 | 0.168 | 5,011,847,280 | 0 | 141,218 | 8.904 | plain |
| 329 | 390 | <code>J??X&#64;?JSCE&#95;</code> | 13 | 2 | 0.908 | 0.260 | 537,923,280 | 0 | 153,149 | 4.757 | plain |
| 330 | 457 | <code>J???GSssFO?</code> | 13 | 2 | 0.910 | 0.263 | 799,261,200 | 0 | 0 | 0.587 | plain |
| 331 | 419 | <code>J??GGcqoVO?</code> | 14 | 2 | 0.912 | 0.277 | 624,140,880 | 0 | 0 | 0.510 | plain |
| 332 | 406 | <code>J???WGpSVO?</code> | 13 | 2 | 0.914 | 0.523 | 563,341,920 | 0 | 0 | 0.560 | plain |
| 333 | 470 | <code>J?E&#64;&#64;&#64;BBQc?</code> | 13 | 1 | 0.920 | 0.194 | 879,752,880 | 0 | 0 | 0.827 | plain |
| 334 | 405 | <code>J???OgEYN&#95;?</code> | 13 | 2 | 0.928 | 0.216 | 562,129,920 | 0 | 7,130 | 1.536 | plain |
| 335 | 64 | <code>J???GSSEF&#64;&#95;</code> | 12 | 12 | 0.933 | 0.565 | 9,325,440 | 0 | 24,512 | 0.527 | plain |
| 336 | 508 | <code>J??Z?Q&#64;KMA?</code> | 13 | 1 | 0.935 | 0.255 | 1,273,884,480 | 0 | 0 | 0.763 | plain |
| 337 | 628 | <code>J??Gh&#95;goME?</code> | 14 | 2 | 0.940 | 0.283 | 5,391,696,960 | 0 | 3,062 | 2.049 | plain |
| 338 | 141 | <code>J????KaUKw?</code> | 12 | 2 | 0.943 | 0.297 | 41,158,080 | 0 | 1,580 | 0.530 | plain |
| 339 | 204 | <code>J??O?SaBF&#95;&#95;</code> | 12 | 2 | 0.952 | 0.299 | 72,925,200 | 0 | 52,474 | 1.416 | plain |
| 340 | 414 | <code>J???WGwoRa?</code> | 13 | 2 | 0.958 | 0.327 | 587,258,400 | 0 | 16,541 | 1.427 | plain |
| 341 | 350 | <code>J???GSpqBg?</code> | 13 | 2 | 0.959 | 0.362 | 417,561,360 | 0 | 0 | 0.414 | plain |
| 342 | 294 | <code>J?C?&#64;KeQcg?</code> | 13 | 4 | 0.960 | 0.435 | 208,198,560 | 0 | 0 | 0.483 | plain |
| 343 | 259 | <code>J??Gg?hSTA?</code> | 12 | 1 | 0.986 | 0.374 | 127,242,960 | 0 | 0 | 0.496 | plain |
| 344 | 298 | <code>J???X&#96;A&#96;Pp?</code> | 13 | 2 | 0.993 | 0.309 | 235,118,640 | 0 | 2,196 | 0.674 | plain |
| 345 | 506 | <code>J??G?kqWeO?</code> | 13 | 1 | 0.997 | 0.272 | 1,233,664,320 | 0 | 0 | 0.975 | plain |
| 346 | 215 | <code>J???W&#95;&#96;PSp?</code> | 12 | 1 | 1.001 | 0.448 | 86,713,440 | 0 | 0 | 0.647 | plain |
| 347 | 260 | <code>J???AEEMPw?</code> | 13 | 6 | 1.010 | 0.436 | 126,988,800 | 0 | 6 | 0.434 | plain |
| 348 | 635 | <code>J&#64;O?OiE&#96;bA?</code> | 14 | 2 | 1.017 | 0.310 | 6,042,251,280 | 0 | 0 | 1.645 | plain |
| 349 | 257 | <code>J???&#95;WEYD&#96;?</code> | 12 | 1 | 1.021 | 0.343 | 124,036,320 | 0 | 2,902 | 0.540 | plain |
| 350 | 277 | <code>J&#95;K??KECXK?</code> | 13 | 16 | 1.024 | 0.471 | 149,719,320 | 0 | 0 | 0.464 | plain |
| 351 | 314 | <code>J?A?GSYWR&#95;?</code> | 13 | 2 | 1.026 | 0.338 | 284,982,480 | 0 | 0 | 0.332 | plain |
| 352 | 511 | <code>JC??WWbRB&#95;?</code> | 14 | 8 | 1.057 | 0.588 | 1,373,893,500 | 0 | 0 | 0.680 | plain |
| 353 | 447 | <code>J???GcLYDc?</code> | 13 | 1 | 1.059 | 0.216 | 770,288,640 | 0 | 7,348 | 1.681 | plain |
| 354 | 420 | <code>J?CaAABBTc?</code> | 14 | 2 | 1.074 | 0.249 | 627,535,560 | 0 | 3,160 | 0.981 | plain |
| 355 | 467 | <code>J?C&#95;ICgScB?</code> | 13 | 1 | 1.080 | 0.497 | 823,781,040 | 0 | 0 | 0.746 | plain |
| 356 | 505 | <code>J??PAQAbB&#96;?</code> | 13 | 1 | 1.088 | 0.342 | 1,220,259,600 | 0 | 988 | 0.901 | plain |
| 357 | 412 | <code>J???WhgcBA&#95;</code> | 13 | 2 | 1.090 | 0.544 | 586,920,960 | 0 | 1,086 | 1.116 | plain |
| 358 | 102 | <code>J????C&#91;HUs?</code> | 12 | 4 | 1.095 | 0.382 | 21,711,960 | 0 | 1,668 | 0.322 | plain |
| 359 | 518 | <code>J??Gg?hWUa?</code> | 13 | 1 | 1.103 | 0.197 | 1,478,489,760 | 0 | 149,625 | 5.797 | plain |
| 360 | 497 | <code>J??&#95;oXO&#95;JA&#95;</code> | 13 | 1 | 1.103 | 0.398 | 1,176,107,040 | 0 | 61,297 | 3.371 | plain |
| 361 | 152 | <code>J???Y?sa&#64;a&#95;</code> | 12 | 2 | 1.113 | 0.331 | 47,457,600 | 0 | 162 | 0.272 | plain |
| 362 | 221 | <code>J???OgeWCo&#95;</code> | 12 | 1 | 1.130 | 0.412 | 90,816,000 | 0 | 324 | 0.327 | plain |
| 363 | 312 | <code>J??W?ObGuc?</code> | 13 | 4 | 1.131 | 0.288 | 271,556,640 | 0 | 70,262 | 2.227 | plain |
| 364 | 779 | <code>J??XAKweEC?</code> | 15 | 2 | 1.151 | 0.318 | 40,263,800,880 | 0 | 0 | 3.750 | plain |
| 365 | 333 | <code>J???Gt?MLH?</code> | 13 | 2 | 1.171 | 0.319 | 358,051,680 | 0 | 152,104 | 3.948 | plain |
| 366 | 342 | <code>J??G&#95;L&#96;aB&#95;&#95;</code> | 13 | 2 | 1.189 | 0.565 | 405,976,800 | 0 | 486 | 0.508 | plain |
| 367 | 580 | <code>J???JC&#91;eFC?</code> | 14 | 4 | 1.198 | 0.378 | 2,930,022,000 | 0 | 1,130 | 0.844 | plain |
| 368 | 345 | <code>J??GjAGcB&#64;&#95;</code> | 13 | 4 | 1.199 | 0.643 | 411,424,800 | 0 | 988 | 0.595 | plain |
| 369 | 583 | <code>J?C&#96;AMEQC&#95;&#95;</code> | 14 | 4 | 1.202 | 0.541 | 3,083,617,560 | 0 | 0 | 0.503 | plain |
| 370 | 368 | <code>J??GH&#95;qoeQ?</code> | 14 | 4 | 1.219 | 0.339 | 459,322,440 | 0 | 486 | 0.451 | plain |
| 371 | 352 | <code>J???&#95;&#91;MXD&#95;?</code> | 13 | 2 | 1.243 | 0.642 | 425,666,640 | 0 | 0 | 0.706 | plain |
| 372 | 383 | <code>J???W&#95;&#96;TLQ?</code> | 13 | 2 | 1.249 | 0.649 | 498,429,120 | 0 | 0 | 1.674 | plain |
| 373 | 504 | <code>J??W&#64;DIWca?</code> | 13 | 1 | 1.257 | 0.434 | 1,215,227,040 | 0 | 0 | 1.410 | plain |
| 374 | 464 | <code>J?Q?&#96;CSIE&#64;&#95;</code> | 13 | 2 | 1.267 | 0.499 | 826,233,120 | 0 | 21,407 | 1.451 | plain |
| 375 | 189 | <code>J??Gi?gKCB&#95;</code> | 12 | 2 | 1.280 | 0.643 | 61,953,840 | 0 | 988 | 0.406 | plain |
| 376 | 483 | <code>J??W&#64;CiOca&#95;</code> | 13 | 1 | 1.288 | 0.392 | 1,043,738,400 | 0 | 9,204 | 3.780 | plain |
| 377 | 337 | <code>J??G&#95;&#95;bHUS?</code> | 13 | 2 | 1.300 | 0.457 | 379,398,480 | 0 | 25,623 | 1.315 | plain |
| 378 | 254 | <code>J??OPCCQL&#96;?</code> | 12 | 1 | 1.302 | 0.583 | 122,522,640 | 0 | 43,641 | 1.399 | plain |
| 379 | 367 | <code>J????Kx&#93;EK?</code> | 14 | 12 | 1.307 | 0.492 | 439,383,960 | 0 | 11,947 | 0.659 | plain |
| 380 | 396 | <code>J?K?GccOkI?</code> | 13 | 2 | 1.308 | 0.651 | 546,309,120 | 0 | 0 | 1.174 | plain |
| 381 | 448 | <code>J??G&#95;CdWUo?</code> | 13 | 1 | 1.312 | 0.362 | 774,626,400 | 0 | 0 | 0.622 | plain |
| 382 | 561 | <code>J?C??&#91;ePf&#95;?</code> | 14 | 4 | 1.351 | 0.512 | 2,386,541,280 | 0 | 0 | 0.924 | plain |
| 383 | 532 | <code>J???GsipF&#95;?</code> | 14 | 4 | 1.363 | 0.489 | 1,543,375,080 | 0 | 0 | 0.473 | plain |
| 384 | 551 | <code>JK???&#91;MKeW?</code> | 15 | 8 | 1.388 | 0.501 | 1,938,682,620 | 0 | 7,276 | 2.158 | plain |
| 385 | 548 | <code>J???xWooMW?</code> | 15 | 8 | 1.388 | 0.588 | 1,895,439,900 | 0 | 34,731 | 3.332 | plain |
| 386 | 438 | <code>J??GgP&#96;cBA&#95;</code> | 13 | 2 | 1.401 | 0.328 | 758,629,920 | 0 | 47,949 | 2.407 | plain |
| 387 | 545 | <code>J???Xb?LMQ?</code> | 14 | 8 | 1.419 | 0.703 | 1,798,704,120 | 0 | 324 | 0.657 | plain |
| 388 | 229 | <code>J??Y&#64;?JKCA&#95;</code> | 12 | 1 | 1.525 | 0.622 | 100,614,480 | 0 | 0 | 0.341 | plain |
| 389 | 436 | <code>J?CkA&#64;?CXF?</code> | 13 | 2 | 1.528 | 0.555 | 747,451,680 | 0 | 7,276 | 2.036 | plain |
| 390 | 530 | <code>J???WgwwEE?</code> | 14 | 4 | 1.530 | 0.681 | 1,538,754,120 | 0 | 1,086 | 0.957 | plain |
| 391 | 382 | <code>J????KM&#91;Vo?</code> | 14 | 12 | 1.535 | 0.522 | 473,803,800 | 0 | 35,839 | 1.963 | plain |
| 392 | 442 | <code>J??G&#95;H&#96;aba?</code> | 13 | 2 | 1.536 | 0.650 | 768,452,400 | 0 | 1,811 | 0.929 | plain |
| 393 | 589 | <code>J??aOw&#91;WCC&#95;</code> | 14 | 2 | 1.549 | 0.513 | 3,430,516,320 | 0 | 0 | 1.288 | plain |
| 394 | 228 | <code>J??H&#95;GXOT?&#95;</code> | 12 | 1 | 1.556 | 0.920 | 101,999,760 | 0 | 0 | 0.357 | plain |
| 395 | 553 | <code>J???WWsov&#95;?</code> | 15 | 8 | 1.558 | 0.358 | 2,008,724,760 | 0 | 12,518 | 1.848 | plain |
| 396 | 666 | <code>J??aHTSeCo?</code> | 15 | 4 | 1.560 | 0.898 | 7,482,016,320 | 0 | 0 | 1.348 | plain |
| 397 | 618 | <code>J&#64;??WxKWCC&#95;</code> | 14 | 2 | 1.593 | 0.758 | 5,052,288,480 | 0 | 0 | 2.571 | plain |
| 398 | 401 | <code>J???OgEWNo?</code> | 13 | 2 | 1.603 | 0.515 | 557,714,400 | 0 | 3,240 | 1.507 | plain |
| 399 | 461 | <code>J??G&#96;H&#95;Qcb?</code> | 13 | 1 | 1.632 | 0.606 | 815,940,480 | 0 | 4,148 | 1.356 | plain |
| 400 | 247 | <code>J????WqOtw?</code> | 13 | 4 | 1.637 | 0.476 | 115,015,680 | 0 | 2,742 | 0.907 | plain |
| 401 | 417 | <code>J??GGoqoVC?</code> | 14 | 2 | 1.642 | 0.956 | 619,152,720 | 0 | 12,015 | 1.352 | plain |
| 402 | 219 | <code>J????CLNFc?</code> | 13 | 8 | 1.643 | 0.584 | 88,374,600 | 0 | 118,801 | 3.142 | plain |
| 403 | 424 | <code>J?E?PCaOYg?</code> | 13 | 2 | 1.658 | 0.716 | 628,494,000 | 0 | 0 | 0.517 | plain |
| 404 | 148 | <code>J???GSSWFo?</code> | 12 | 4 | 1.693 | 1.315 | 46,225,200 | 0 | 360 | 0.238 | plain |
| 405 | 501 | <code>J??G&#95;D&#96;hAq?</code> | 13 | 1 | 1.714 | 0.639 | 1,185,742,560 | 0 | 7,432 | 1.756 | plain |
| 406 | 570 | <code>J???GSTYf&#95;?</code> | 14 | 2 | 1.723 | 0.528 | 2,612,708,640 | 0 | 15,984 | 2.560 | plain |
| 407 | 275 | <code>J???WggWC&#96;&#95;</code> | 12 | 1 | 1.746 | 0.754 | 147,502,560 | 0 | 2,172 | 0.780 | plain |
| 408 | 418 | <code>J???wx&#95;XCP?</code> | 14 | 4 | 1.750 | 0.580 | 662,084,520 | 0 | 0 | 0.777 | plain |
| 409 | 402 | <code>J??G?daXCo&#95;</code> | 13 | 2 | 1.751 | 0.814 | 561,707,520 | 0 | 121,757 | 3.124 | plain |
| 410 | 549 | <code>J???WGpoVo?</code> | 14 | 8 | 1.753 | 0.721 | 1,853,850,360 | 0 | 2,520 | 1.479 | plain |
| 411 | 434 | <code>J??G&#95;&#95;bPTS?</code> | 13 | 1 | 1.758 | 0.772 | 751,544,400 | 0 | 3,226 | 1.797 | plain |
| 412 | 265 | <code>J???GWqMEE?</code> | 13 | 4 | 1.759 | 1.316 | 129,583,320 | 0 | 19,070 | 0.760 | plain |
| 413 | 234 | <code>J???K?YXBq?</code> | 13 | 8 | 1.762 | 1.003 | 101,903,040 | 0 | 1,170 | 0.434 | plain |
| 414 | 474 | <code>J?C&#95;ICiSCA&#95;</code> | 13 | 1 | 1.772 | 0.953 | 921,345,600 | 0 | 0 | 0.816 | plain |
| 415 | 524 | <code>J???Wwk&#91;EC?</code> | 14 | 4 | 1.804 | 1.232 | 1,536,252,240 | 0 | 0 | 1.104 | plain |
| 416 | 778 | <code>J??GhTSiE&#95;?</code> | 15 | 2 | 1.805 | 0.604 | 40,232,767,920 | 0 | 0 | 5.230 | plain |
| 417 | 291 | <code>J???K?J&#92;Bo?</code> | 13 | 6 | 1.810 | 0.789 | 192,881,040 | 0 | 0 | 0.356 | plain |
| 418 | 416 | <code>J??GH&#95;qoUS?</code> | 14 | 4 | 1.852 | 1.062 | 605,154,720 | 0 | 26,818 | 1.180 | plain |
| 419 | 567 | <code>J???wx&#95;XCp?</code> | 15 | 8 | 1.862 | 0.969 | 2,601,615,120 | 0 | 108,130 | 5.678 | plain |
| 420 | 356 | <code>J??G&#95;L&#95;YCb?</code> | 13 | 2 | 1.897 | 0.837 | 433,385,280 | 0 | 20,295 | 1.102 | plain |
| 421 | 61 | <code>J????CDEfw?</code> | 12 | 12 | 1.919 | 0.997 | 8,940,360 | 0 | 50,901 | 1.318 | plain |
| 422 | 689 | <code>J?CiC?Ro&#64;E&#95;</code> | 14 | 2 | 1.928 | 0.753 | 9,842,966,760 | 0 | 28,166 | 8.458 | plain |
| 423 | 534 | <code>J?CaAABb&#64;e?</code> | 14 | 4 | 1.989 | 1.129 | 1,547,345,160 | 0 | 7,276 | 1.296 | plain |
| 424 | 564 | <code>J???&#95;WEyF&#96;?</code> | 14 | 6 | 2.014 | 0.776 | 2,466,355,680 | 0 | 324,834 | 10.901 | plain |
| 425 | 533 | <code>J???GSwpV&#95;?</code> | 14 | 4 | 2.029 | 0.925 | 1,548,139,680 | 0 | 2,088 | 1.189 | plain |
| 426 | 445 | <code>J???WGpqBa?</code> | 13 | 2 | 2.031 | 0.741 | 769,280,400 | 0 | 6,919 | 1.168 | plain |
| 427 | 749 | <code>J??WpLWwF??</code> | 16 | 16 | 2.034 | 0.838 | 24,935,304,660 | 0 | 0 | 1.365 | plain |
| 428 | 554 | <code>J???wx&#95;&#96;Jo?</code> | 15 | 8 | 2.038 | 1.165 | 2,435,762,340 | 0 | 7,354 | 3.782 | plain |
| 429 | 357 | <code>J??OOCL&#91;FA?</code> | 13 | 2 | 2.042 | 1.261 | 433,624,320 | 0 | 31,351 | 1.375 | plain |
| 430 | 660 | <code>J???WGpsVO?</code> | 14 | 2 | 2.051 | 0.610 | 7,445,892,960 | 0 | 24,070 | 5.015 | plain |
| 431 | 538 | <code>J???WWs&#91;EE?</code> | 14 | 4 | 2.070 | 0.813 | 1,573,922,280 | 0 | 2,924 | 1.438 | plain |
| 432 | 587 | <code>J??GICpkES?</code> | 14 | 2 | 2.072 | 0.806 | 3,397,169,280 | 0 | 2,708 | 1.558 | plain |
| 433 | 620 | <code>J??G&#95;GisVA?</code> | 14 | 2 | 2.087 | 0.592 | 5,107,566,480 | 0 | 127,816 | 7.318 | plain |
| 434 | 479 | <code>J&#64;&#64;KO&#95;&#96;OKA&#95;</code> | 13 | 2 | 2.090 | 0.742 | 1,021,014,960 | 0 | 0 | 0.735 | plain |
| 435 | 767 | <code>JK??WWbSCW&#95;</code> | 15 | 4 | 2.109 | 0.693 | 35,740,558,200 | 0 | 160,256 | 17.370 | plain |
| 436 | 711 | <code>J?C&#96;ATIdCg?</code> | 15 | 8 | 2.149 | 1.013 | 11,965,408,560 | 0 | 0 | 1.029 | plain |
| 437 | 310 | <code>J???GStqf&#95;?</code> | 15 | 8 | 2.149 | 0.631 | 272,889,240 | 0 | 4,287 | 1.251 | plain |
| 438 | 376 | <code>J???GOR&#123;FW?</code> | 14 | 12 | 2.168 | 1.062 | 462,220,920 | 0 | 8,772 | 1.247 | plain |
| 439 | 562 | <code>J??G&#95;&#95;FWvO?</code> | 14 | 4 | 2.170 | 0.762 | 2,387,491,200 | 0 | 46,679 | 3.128 | plain |
| 440 | 299 | <code>J???PhA&#96;&#96;p?</code> | 13 | 2 | 2.178 | 0.719 | 235,145,280 | 0 | 0 | 0.730 | plain |
| 441 | 328 | <code>J??GiA?IXb?</code> | 13 | 4 | 2.180 | 0.625 | 331,878,720 | 0 | 25,484 | 2.653 | plain |
| 442 | 683 | <code>J??Gg&#64;&#96;iUa?</code> | 14 | 2 | 2.195 | 0.440 | 9,526,680,960 | 0 | 1,048,629 | 30.209 | plain |
| 443 | 446 | <code>J??G&#95;H&#96;Iea?</code> | 13 | 1 | 2.210 | 1.280 | 773,892,000 | 0 | 14,355 | 1.472 | plain |
| 444 | 450 | <code>J??G&#96;CSQTD?</code> | 13 | 1 | 2.211 | 0.740 | 790,235,760 | 0 | 3,178 | 2.435 | plain |
| 445 | 566 | <code>J?C??&#92;o&#96;bK?</code> | 14 | 4 | 2.219 | 1.347 | 2,522,859,600 | 0 | 92,921 | 5.563 | plain |
| 446 | 575 | <code>J??G&#64;fALES?</code> | 14 | 4 | 2.220 | 0.961 | 2,867,100,000 | 0 | 46,906 | 2.435 | plain |
| 447 | 389 | <code>J???IAILPq?</code> | 13 | 2 | 2.250 | 0.873 | 526,826,640 | 0 | 25,339 | 2.283 | plain |
| 448 | 201 | <code>J??G?caTDO&#95;</code> | 12 | 2 | 2.251 | 1.884 | 71,334,000 | 0 | 39,664 | 1.013 | plain |
| 449 | 499 | <code>J??WPDOWcB?</code> | 13 | 1 | 2.260 | 1.060 | 1,178,484,480 | 0 | 0 | 0.969 | plain |
| 450 | 638 | <code>J?C?YCdhE&#95;?</code> | 14 | 1 | 2.297 | 1.321 | 6,149,992,800 | 0 | 0 | 2.051 | plain |
| 451 | 288 | <code>J???&#91;?D&#91;Jo?</code> | 13 | 6 | 2.356 | 1.166 | 189,405,600 | 0 | 1,232 | 0.574 | plain |
| 452 | 276 | <code>J???WgGWL&#96;?</code> | 12 | 1 | 2.358 | 0.796 | 147,547,200 | 0 | 20,087 | 1.156 | plain |
| 453 | 704 | <code>J?CHAEDSdG?</code> | 14 | 1 | 2.366 | 0.810 | 10,863,454,320 | 0 | 0 | 1.974 | plain |
| 454 | 661 | <code>J?CH&#64;HBdEC?</code> | 14 | 1 | 2.373 | 1.014 | 7,364,283,120 | 0 | 0 | 1.695 | plain |
| 455 | 279 | <code>J???GSsME&#64;&#95;</code> | 13 | 8 | 2.381 | 1.051 | 164,470,800 | 0 | 256,004 | 4.671 | plain |
| 456 | 341 | <code>J???GSopFo?</code> | 13 | 4 | 2.399 | 1.038 | 395,814,480 | 0 | 2,520 | 0.912 | plain |
| 457 | 622 | <code>J??G&#95;CdwUo?</code> | 14 | 2 | 2.431 | 0.709 | 5,112,137,040 | 0 | 23,274 | 3.423 | plain |
| 458 | 578 | <code>J???Wxo&#96;BC&#95;</code> | 14 | 2 | 2.457 | 1.593 | 2,869,273,920 | 0 | 4,602 | 3.346 | plain |
| 459 | 338 | <code>J??GhP&#64;&#95;&#96;&#96;&#95;</code> | 13 | 2 | 2.460 | 1.189 | 381,030,480 | 0 | 38,706 | 1.911 | plain |
| 460 | 422 | <code>J?M??&#96;BOpK?</code> | 13 | 2 | 2.468 | 1.577 | 619,443,600 | 0 | 0 | 0.794 | plain |
| 461 | 465 | <code>J??G&#95;STWfG?</code> | 14 | 2 | 2.490 | 0.854 | 842,154,480 | 0 | 33,647 | 2.060 | plain |
| 462 | 410 | <code>J????ED&#93;bw?</code> | 14 | 24 | 2.498 | 0.764 | 572,978,820 | 0 | 344,722 | 10.279 | plain |
| 463 | 456 | <code>J?C?&#64;KiPcg?</code> | 13 | 1 | 2.550 | 0.963 | 797,638,080 | 0 | 0 | 1.680 | plain |
| 464 | 558 | <code>J?C?&#64;LEYCk?</code> | 14 | 4 | 2.606 | 1.072 | 2,382,490,800 | 0 | 42,615 | 3.703 | plain |
| 465 | 471 | <code>J???Wh&#95;YC&#96;&#95;</code> | 13 | 2 | 2.620 | 0.926 | 889,545,120 | 0 | 219,766 | 5.643 | plain |
| 466 | 517 | <code>J???Wy?Wj&#96;?</code> | 14 | 4 | 2.636 | 0.879 | 1,446,444,840 | 0 | 120,727 | 4.231 | plain |
| 467 | 468 | <code>J?C&#95;GT&#64;&#91;CD?</code> | 13 | 1 | 2.677 | 1.382 | 823,619,280 | 0 | 0 | 0.782 | plain |
| 468 | 488 | <code>J???gxaYCW?</code> | 14 | 2 | 2.682 | 1.467 | 1,110,901,200 | 0 | 0 | 1.428 | plain |
| 469 | 597 | <code>J???WGwsVA?</code> | 14 | 4 | 2.701 | 1.341 | 3,843,953,040 | 0 | 85,048 | 5.540 | plain |
| 470 | 380 | <code>J??GOkqPD?&#95;</code> | 13 | 1 | 2.705 | 1.272 | 503,941,200 | 0 | 0 | 0.842 | plain |
| 471 | 300 | <code>J???GU?&#92;Bp?</code> | 13 | 6 | 2.720 | 0.835 | 237,815,520 | 0 | 8,772 | 1.871 | plain |
| 472 | 491 | <code>J??PQ?L&#95;R&#95;&#95;</code> | 13 | 1 | 2.724 | 1.509 | 1,130,245,680 | 0 | 2,172 | 1.605 | plain |
| 473 | 440 | <code>J??Gg?hSVA?</code> | 13 | 2 | 2.765 | 1.511 | 760,145,760 | 0 | 33,360 | 2.568 | plain |
| 474 | 765 | <code>J?CHA&#64;o&#96;sM?</code> | 15 | 4 | 2.774 | 0.598 | 35,300,811,720 | 0 | 57,752 | 24.836 | plain |
| 475 | 330 | <code>J????Kxpfo?</code> | 15 | 24 | 2.775 | 1.199 | 357,099,600 | 0 | 215,851 | 5.798 | plain |
| 476 | 363 | <code>J????&#92;o&#91;cX?</code> | 14 | 12 | 2.776 | 1.828 | 436,267,320 | 0 | 29,351 | 1.288 | plain |
| 477 | 543 | <code>J???Wxa&#91;CW?</code> | 14 | 4 | 2.781 | 2.034 | 1,708,414,080 | 0 | 0 | 1.002 | plain |
| 478 | 458 | <code>J??GQKoKeH?</code> | 14 | 2 | 2.818 | 0.812 | 837,464,640 | 0 | 49,561 | 2.604 | plain |
| 479 | 455 | <code>J?C?PGePca?</code> | 13 | 1 | 2.845 | 1.081 | 797,611,200 | 0 | 0 | 1.644 | plain |
| 480 | 629 | <code>J??G?kqqFC?</code> | 14 | 2 | 2.856 | 1.590 | 5,417,746,800 | 0 | 140,578 | 6.184 | plain |
| 481 | 285 | <code>J?Cg??RGuE?</code> | 13 | 8 | 2.857 | 2.273 | 176,120,040 | 0 | 17,831 | 1.300 | plain |
| 482 | 348 | <code>J??K?CTYBa?</code> | 13 | 2 | 2.869 | 1.159 | 413,862,960 | 0 | 14,189 | 1.197 | plain |
| 483 | 344 | <code>J?C?PKePC&#95;&#95;</code> | 13 | 2 | 2.907 | 1.156 | 416,208,960 | 0 | 0 | 0.869 | plain |
| 484 | 478 | <code>J???GYB&#91;bo?</code> | 14 | 6 | 2.912 | 1.244 | 967,748,880 | 0 | 22,524 | 1.191 | plain |
| 485 | 710 | <code>J?LO&#64;EA&#95;aB&#95;</code> | 14 | 2 | 2.931 | 1.457 | 12,192,199,200 | 0 | 7,276 | 10.578 | plain |
| 486 | 747 | <code>J&#64;o??KES&#92;K?</code> | 15 | 8 | 2.965 | 1.262 | 23,871,881,640 | 0 | 7,276 | 9.907 | plain |
| 487 | 433 | <code>J??G&#96;CTQDC&#95;</code> | 13 | 1 | 3.016 | 1.754 | 748,762,320 | 0 | 63,585 | 3.271 | plain |
| 488 | 252 | <code>J??Gi?g&#95;Ha&#95;</code> | 12 | 1 | 3.024 | 1.757 | 120,593,040 | 0 | 2,172 | 0.751 | plain |
| 489 | 214 | <code>J???Wg&#96;QC&#96;&#95;</code> | 12 | 1 | 3.043 | 1.017 | 86,462,880 | 0 | 44,432 | 1.314 | plain |
| 490 | 536 | <code>J???GU&#64;&#92;Bp?</code> | 14 | 6 | 3.088 | 0.917 | 1,575,747,120 | 0 | 385,949 | 10.558 | plain |
| 491 | 525 | <code>J??GOl&#95;cJK?</code> | 14 | 4 | 3.105 | 1.435 | 1,541,896,200 | 0 | 7,354 | 1.743 | plain |
| 492 | 253 | <code>J??&#95;OcKSD&#64;&#95;</code> | 12 | 1 | 3.116 | 2.394 | 122,251,440 | 0 | 26,469 | 1.110 | plain |
| 493 | 398 | <code>J??G&#95;&#95;FYDE?</code> | 13 | 2 | 3.116 | 1.806 | 547,893,840 | 0 | 20,677 | 1.661 | plain |
| 494 | 286 | <code>J????CL&#91;dw?</code> | 13 | 4 | 3.130 | 1.076 | 176,220,720 | 0 | 379,606 | 8.579 | plain |
| 495 | 685 | <code>J?C?&#64;LEIeg?</code> | 14 | 1 | 3.151 | 0.934 | 9,544,572,960 | 0 | 136,005 | 10.427 | plain |
| 496 | 358 | <code>J??G&#95;D&#96;XCq?</code> | 13 | 2 | 3.183 | 2.703 | 434,807,520 | 0 | 22,908 | 1.078 | plain |
| 497 | 727 | <code>J??XAP&#95;ccF?</code> | 14 | 1 | 3.225 | 0.955 | 15,474,438,240 | 0 | 185,481 | 15.258 | plain |
| 498 | 379 | <code>J?C&#95;AEARD&#95;&#95;</code> | 13 | 4 | 3.235 | 2.117 | 481,770,600 | 0 | 96,548 | 2.215 | plain |
| 499 | 568 | <code>J??GOkUYF&#95;?</code> | 15 | 8 | 3.263 | 1.368 | 2,628,058,860 | 0 | 50,969 | 3.357 | plain |
| 500 | 591 | <code>J?CPXXOWC&#64;&#95;</code> | 15 | 8 | 3.296 | 1.410 | 3,480,702,600 | 0 | 0 | 1.132 | plain |
| 501 | 598 | <code>J?KPADA&#96;KI?</code> | 14 | 4 | 3.330 | 1.398 | 3,897,654,480 | 0 | 0 | 0.927 | plain |
| 502 | 726 | <code>J?HO?UAcbB?</code> | 14 | 1 | 3.351 | 1.120 | 14,989,387,920 | 0 | 20,514 | 10.543 | plain |
| 503 | 668 | <code>J?C&#95;&#96;DDaeW?</code> | 15 | 2 | 3.402 | 1.356 | 7,772,991,120 | 0 | 85,874 | 6.581 | plain |
| 504 | 498 | <code>J??&#91;&#64;?gSQF?</code> | 13 | 1 | 3.404 | 1.340 | 1,178,388,960 | 0 | 8,264 | 2.939 | plain |
| 505 | 669 | <code>J?K?IEDSdG?</code> | 14 | 2 | 3.436 | 1.712 | 7,786,845,120 | 0 | 0 | 2.605 | plain |
| 506 | 391 | <code>J??W&#64;CaQcb?</code> | 13 | 2 | 3.463 | 1.315 | 539,313,360 | 0 | 0 | 1.917 | plain |
| 507 | 623 | <code>J??GAeaLES?</code> | 14 | 2 | 3.488 | 2.573 | 5,135,843,280 | 0 | 41,640 | 3.794 | plain |
| 508 | 664 | <code>J?HOCEAEbB?</code> | 14 | 2 | 3.536 | 2.051 | 7,493,552,400 | 0 | 7,276 | 4.828 | plain |
| 509 | 335 | <code>J??Gk?&#64;YJ&#96;?</code> | 13 | 4 | 3.547 | 1.420 | 360,726,000 | 0 | 59,230 | 2.338 | plain |
| 510 | 657 | <code>JB&#95;??K&#96;P&#95;&#92;?</code> | 14 | 2 | 3.603 | 1.404 | 7,258,305,600 | 0 | 30,654 | 12.807 | plain |
| 511 | 537 | <code>J???&#95;&#91;M&#91;FG?</code> | 14 | 4 | 3.642 | 1.900 | 1,569,611,520 | 0 | 80,586 | 3.277 | plain |
| 512 | 592 | <code>J??W?QQWrE?</code> | 14 | 4 | 3.660 | 1.294 | 3,688,620,480 | 0 | 872,826 | 23.717 | plain |
| 513 | 411 | <code>J???&#95;WEYF&#96;?</code> | 13 | 2 | 3.671 | 1.549 | 579,592,800 | 0 | 190,001 | 5.075 | plain |
| 514 | 381 | <code>J????KM&#93;Fa?</code> | 14 | 12 | 3.674 | 1.391 | 473,468,280 | 0 | 179,726 | 4.461 | plain |
| 515 | 753 | <code>J??GhOoo&#93;B?</code> | 15 | 8 | 3.676 | 1.393 | 31,279,307,760 | 0 | 17,358,840 | 298.243 | plain |
| 516 | 108 | <code>J????CDMew?</code> | 12 | 4 | 3.746 | 1.223 | 26,048,160 | 0 | 121,234 | 3.115 | plain |
| 517 | 633 | <code>J??HGtO&#95;JG&#95;</code> | 14 | 1 | 3.820 | 1.658 | 5,751,619,680 | 0 | 114,513 | 7.177 | plain |
| 518 | 494 | <code>J??&#95;oHHcBA&#95;</code> | 13 | 1 | 3.822 | 1.265 | 1,164,547,200 | 0 | 152,440 | 5.226 | plain |
| 519 | 282 | <code>J????LAMLw?</code> | 13 | 6 | 3.835 | 1.936 | 170,044,800 | 0 | 1,426 | 1.793 | plain |
| 520 | 502 | <code>J??G&#95;CdqBa?</code> | 13 | 1 | 3.989 | 1.311 | 1,186,007,520 | 0 | 20,137 | 1.925 | plain |
| 521 | 177 | <code>J????&#91;qRD&#95;&#95;</code> | 13 | 8 | 3.998 | 2.808 | 53,911,440 | 0 | 17,493 | 0.521 | plain |
| 522 | 571 | <code>JK???&#91;MHao?</code> | 14 | 4 | 4.113 | 2.373 | 2,688,739,440 | 0 | 0 | 1.574 | plain |
| 523 | 755 | <code>J&#64;SaCA?&#64;wN?</code> | 15 | 8 | 4.113 | 1.302 | 33,184,281,720 | 0 | 28,876 | 33.051 | plain |
| 524 | 150 | <code>J????CLKfw?</code> | 13 | 16 | 4.140 | 1.848 | 46,342,800 | 0 | 205,405 | 4.494 | plain |
| 525 | 490 | <code>J?CPACdQcW?</code> | 14 | 2 | 4.192 | 2.055 | 1,118,545,200 | 0 | 0 | 0.837 | plain |
| 526 | 705 | <code>J&#64;O?OmC&#96;b&#64;?</code> | 14 | 1 | 4.197 | 2.014 | 10,867,238,400 | 0 | 0 | 2.992 | plain |
| 527 | 462 | <code>J???&#95;&#91;kPd&#95;?</code> | 13 | 1 | 4.204 | 2.303 | 816,212,160 | 0 | 0 | 1.224 | plain |
| 528 | 616 | <code>J?C?XHC&#91;CF?</code> | 14 | 2 | 4.213 | 1.546 | 5,012,765,160 | 0 | 14,552 | 5.939 | plain |
| 529 | 593 | <code>J???ZC&#91;dF??</code> | 14 | 2 | 4.215 | 2.028 | 3,666,837,600 | 0 | 0 | 1.052 | plain |
| 530 | 788 | <code>JW?G&#95;KXPco?</code> | 15 | 4 | 4.262 | 2.122 | 51,394,727,520 | 0 | 0 | 6.212 | plain |
| 531 | 527 | <code>J?Cg?dAWcB?</code> | 13 | 1 | 4.282 | 2.046 | 1,533,719,280 | 0 | 0 | 1.791 | plain |
| 532 | 748 | <code>JG??wwceE&#64;?</code> | 15 | 4 | 4.332 | 3.539 | 23,870,005,440 | 0 | 0 | 2.799 | plain |
| 533 | 188 | <code>J??G&#96;CCEN&#64;?</code> | 12 | 2 | 4.355 | 4.069 | 61,529,280 | 0 | 19,147 | 0.650 | plain |
| 534 | 528 | <code>J???GSpqFg?</code> | 14 | 4 | 4.454 | 2.283 | 1,517,434,200 | 0 | 4,860 | 1.681 | plain |
| 535 | 569 | <code>J???GToLUS?</code> | 14 | 2 | 4.514 | 1.424 | 2,608,099,920 | 0 | 1,077 | 2.591 | plain |
| 536 | 521 | <code>J??Gh&#64;HgAa&#95;</code> | 13 | 1 | 4.527 | 2.265 | 1,482,034,800 | 0 | 16,500 | 3.320 | plain |
| 537 | 634 | <code>J??GPDScRK?</code> | 14 | 1 | 4.533 | 1.742 | 6,108,169,920 | 0 | 23,932 | 6.974 | plain |
| 538 | 489 | <code>J??W?ObSdE?</code> | 13 | 1 | 4.542 | 2.207 | 1,118,234,160 | 0 | 317,330 | 9.868 | plain |
| 539 | 752 | <code>J&#64;???&#94;OJa&#91;?</code> | 15 | 6 | 4.585 | 1.685 | 31,094,358,000 | 0 | 627,034 | 38.345 | plain |
| 540 | 493 | <code>J??&#91;&#64;&#64;&#64;IIe?</code> | 13 | 1 | 4.588 | 2.719 | 1,138,705,200 | 0 | 3,160 | 1.977 | plain |
| 541 | 812 | <code>JG?WpDCaKa?</code> | 15 | 2 | 4.603 | 2.578 | 71,487,714,240 | 0 | 0 | 6.779 | plain |
| 542 | 579 | <code>J???Olg&#96;bg?</code> | 14 | 2 | 4.612 | 1.923 | 2,873,512,800 | 0 | 119,447 | 5.376 | plain |
| 543 | 655 | <code>J?K??LEcRK?</code> | 14 | 2 | 4.639 | 3.244 | 7,186,197,840 | 0 | 0 | 8.816 | plain |
| 544 | 695 | <code>J&#64;S?HDA&#96;KI?</code> | 14 | 2 | 4.644 | 1.779 | 10,156,115,520 | 0 | 0 | 3.342 | plain |
| 545 | 730 | <code>J??GHooomD?</code> | 15 | 8 | 4.670 | 1.997 | 17,650,063,680 | 0 | 3,143,328 | 64.769 | plain |
| 546 | 574 | <code>J??GHbAMEE?</code> | 14 | 4 | 4.809 | 1.837 | 2,858,983,560 | 0 | 34,488 | 2.084 | plain |
| 547 | 576 | <code>J???OlcYCc&#95;</code> | 14 | 2 | 4.885 | 1.685 | 2,846,912,400 | 0 | 673,347 | 15.811 | plain |
| 548 | 676 | <code>J???WWRZF&#95;?</code> | 15 | 8 | 4.901 | 3.048 | 8,629,505,280 | 0 | 46,679 | 4.097 | plain |
| 549 | 430 | <code>J?Cg?caOcB&#95;</code> | 13 | 2 | 4.927 | 1.666 | 705,212,640 | 0 | 7,276 | 3.128 | plain |
| 550 | 636 | <code>J???gwkYEC?</code> | 14 | 1 | 5.043 | 2.561 | 6,152,034,240 | 0 | 0 | 3.435 | plain |
| 551 | 637 | <code>J??G&#96;bAXCU?</code> | 14 | 1 | 5.156 | 2.681 | 6,105,911,040 | 0 | 24,764 | 4.930 | plain |
| 552 | 707 | <code>J??G&#95;&#95;FyFE?</code> | 15 | 12 | 5.172 | 1.773 | 11,203,233,240 | 0 | 1,785,033 | 34.123 | plain |
| 553 | 334 | <code>J???GT&#64;MLg?</code> | 13 | 2 | 5.177 | 2.188 | 358,455,600 | 0 | 8,854 | 1.287 | plain |
| 554 | 595 | <code>J??GGaWWrE?</code> | 14 | 4 | 5.185 | 2.641 | 3,743,402,400 | 0 | 14,585 | 5.620 | plain |
| 555 | 397 | <code>J??G&#95;&#95;bXCU?</code> | 13 | 2 | 5.198 | 2.812 | 547,768,800 | 0 | 7,432 | 1.596 | plain |
| 556 | 671 | <code>J&#64;o??KUPdA?</code> | 14 | 2 | 5.231 | 3.453 | 7,793,978,400 | 0 | 0 | 2.987 | plain |
| 557 | 717 | <code>J?K?GdD&#95;bG&#95;</code> | 14 | 1 | 5.337 | 2.101 | 13,950,350,640 | 0 | 33,854 | 14.906 | plain |
| 558 | 473 | <code>J???WgG&#91;N&#64;?</code> | 13 | 2 | 5.413 | 3.266 | 910,754,400 | 0 | 112,785 | 5.348 | plain |
| 559 | 301 | <code>J???GtgcBG&#95;</code> | 13 | 2 | 5.437 | 4.780 | 235,167,840 | 0 | 162 | 0.384 | plain |
| 560 | 563 | <code>J???OgEwNo?</code> | 14 | 6 | 5.478 | 1.982 | 2,456,424,240 | 0 | 11,611 | 4.746 | plain |
| 561 | 672 | <code>J&#64;o?GccOkI?</code> | 14 | 2 | 5.501 | 2.638 | 7,799,335,200 | 0 | 0 | 2.661 | plain |
| 562 | 611 | <code>J?C?&#64;LEabg?</code> | 14 | 2 | 5.504 | 3.316 | 5,001,829,320 | 0 | 7,432 | 4.009 | plain |
| 563 | 441 | <code>J??GhPOWCB&#95;</code> | 13 | 2 | 5.514 | 1.999 | 760,408,320 | 0 | 22,591 | 2.034 | plain |
| 564 | 841 | <code>J?C?&#64;LIpdg?</code> | 15 | 1 | 5.682 | 2.472 | 135,032,453,280 | 0 | 4,085,695 | 144.730 | plain |
| 565 | 665 | <code>J???gwkofO?</code> | 15 | 2 | 5.715 | 2.807 | 7,679,582,640 | 0 | 115,254 | 8.701 | plain |
| 566 | 702 | <code>J?C&#95;QABTDE?</code> | 14 | 1 | 5.724 | 2.223 | 10,788,652,560 | 0 | 14,388 | 6.257 | plain |
| 567 | 496 | <code>J???WGpUFA?</code> | 13 | 1 | 5.743 | 3.812 | 1,168,058,400 | 0 | 23,787 | 2.262 | plain |
| 568 | 443 | <code>J?Ck?&#95;&#95;OYF?</code> | 13 | 2 | 5.756 | 3.769 | 767,812,320 | 0 | 3,556 | 1.943 | plain |
| 569 | 318 | <code>J???GuAXJo?</code> | 14 | 4 | 5.765 | 2.984 | 301,080,960 | 0 | 2,199 | 0.871 | plain |
| 570 | 867 | <code>JW??WgWO&#123;w?</code> | 16 | 12 | 5.856 | 4.437 | 226,200,689,360 | 0 | 28,166 | 32.018 | plain |
| 571 | 654 | <code>J?K??lEgAK&#95;</code> | 14 | 2 | 5.856 | 2.270 | 7,170,387,600 | 0 | 681,011 | 23.262 | plain |
| 572 | 724 | <code>J?C&#64;IADaR&#95;&#95;</code> | 14 | 1 | 5.876 | 1.568 | 14,892,298,800 | 0 | 1,953,082 | 44.755 | plain |
| 573 | 632 | <code>J??A&#91;WoLEP?</code> | 15 | 4 | 5.969 | 2.610 | 5,672,859,240 | 0 | 107,643 | 6.012 | plain |
| 574 | 552 | <code>J?G?iIGcB&#64;&#95;</code> | 13 | 1 | 5.990 | 4.948 | 1,982,992,560 | 0 | 3,160 | 2.307 | plain |
| 575 | 588 | <code>J???QKsMEK?</code> | 14 | 2 | 6.102 | 1.889 | 3,394,328,880 | 0 | 149,469 | 6.496 | plain |
| 576 | 627 | <code>J??G&#95;CdqFa?</code> | 14 | 2 | 6.107 | 2.639 | 5,354,441,760 | 0 | 1,203,727 | 25.207 | plain |
| 577 | 283 | <code>J????DDNDs?</code> | 13 | 6 | 6.119 | 2.522 | 173,299,200 | 0 | 47,218 | 2.509 | plain |
| 578 | 336 | <code>J???GSsOTo&#95;</code> | 13 | 2 | 6.143 | 3.816 | 374,643,360 | 0 | 252,501 | 6.095 | plain |
| 579 | 143 | <code>J???W&#95;SG&#93;Q?</code> | 12 | 2 | 6.220 | 4.909 | 43,634,880 | 0 | 21,545 | 0.726 | plain |
| 580 | 451 | <code>J??G&#95;&#95;dQdE?</code> | 13 | 1 | 6.266 | 3.389 | 790,240,080 | 0 | 206,213 | 5.715 | plain |
| 581 | 386 | <code>J???YACKXq?</code> | 13 | 2 | 6.272 | 2.729 | 516,984,720 | 0 | 158,652 | 5.111 | plain |
| 582 | 371 | <code>J????&#93;A&#91;Jw?</code> | 14 | 12 | 6.311 | 4.664 | 461,189,640 | 0 | 1,698 | 1.847 | plain |
| 583 | 607 | <code>J&#64;???&#91;UYC&#91;?</code> | 14 | 2 | 6.375 | 2.044 | 4,871,127,600 | 0 | 712,812 | 21.672 | plain |
| 584 | 531 | <code>J&#64;O??&#91;U&#96;f??</code> | 14 | 4 | 6.510 | 6.138 | 1,539,927,240 | 0 | 0 | 0.568 | plain |
| 585 | 540 | <code>J?K??KEC&#94;K?</code> | 14 | 8 | 6.547 | 3.878 | 1,604,013,000 | 0 | 1,284,996 | 29.036 | plain |
| 586 | 535 | <code>J??GOl&#95;&#91;CL?</code> | 14 | 4 | 6.547 | 2.677 | 1,565,355,240 | 0 | 114,008 | 3.985 | plain |
| 587 | 626 | <code>J???OkeqBg?</code> | 14 | 2 | 6.766 | 4.718 | 5,122,926,000 | 0 | 20,137 | 3.865 | plain |
| 588 | 469 | <code>J???WWrrF&#95;?</code> | 16 | 32 | 6.906 | 5.061 | 853,365,000 | 0 | 12,518 | 2.140 | plain |
| 589 | 175 | <code>J???GSSME&#64;&#95;</code> | 12 | 2 | 6.983 | 3.295 | 54,358,800 | 0 | 83,267 | 1.853 | plain |
| 590 | 810 | <code>J?Ca?&#93;O&#96;b&#64;&#95;</code> | 15 | 2 | 7.059 | 2.442 | 70,669,653,600 | 0 | 8,950,212 | 6.482 | memoized |
| 591 | 815 | <code>J??OpPgpCM?</code> | 15 | 1 | 7.103 | 2.387 | 79,969,464,960 | 0 | 304,533 | 32.471 | plain |
| 592 | 274 | <code>J???Xe?RJ&#96;?</code> | 14 | 8 | 7.209 | 4.068 | 149,173,200 | 0 | 53,316 | 1.597 | plain |
| 593 | 519 | <code>J???wwkSD?&#95;</code> | 14 | 4 | 7.287 | 4.925 | 1,530,896,160 | 0 | 0 | 1.589 | plain |
| 594 | 427 | <code>J??GOl&#95;&#95;jg?</code> | 14 | 2 | 7.328 | 4.406 | 786,944,880 | 0 | 3,193 | 1.661 | plain |
| 595 | 745 | <code>J???YWqkEW?</code> | 15 | 4 | 7.347 | 3.601 | 22,087,052,280 | 0 | 15,106 | 6.325 | plain |
| 596 | 577 | <code>J???GWw&#91;eE?</code> | 14 | 2 | 7.394 | 3.551 | 2,847,361,680 | 0 | 479,661 | 13.944 | plain |
| 597 | 170 | <code>J???GS&#95;TKp?</code> | 12 | 2 | 7.592 | 6.261 | 52,761,600 | 0 | 77,390 | 2.006 | plain |
| 598 | 693 | <code>JCHG?caOcB&#95;</code> | 14 | 2 | 7.685 | 3.798 | 10,101,002,880 | 0 | 10,832 | 10.279 | plain |
| 599 | 703 | <code>J?CaCCKSTD?</code> | 14 | 1 | 7.744 | 3.908 | 10,860,375,120 | 0 | 88,523 | 8.320 | plain |
| 600 | 667 | <code>J&#64;??YIGSLA&#95;</code> | 14 | 2 | 7.835 | 3.941 | 7,693,985,040 | 0 | 2,209,139 | 41.854 | plain |
| 601 | 520 | <code>J??Gg?hoRa?</code> | 13 | 1 | 7.866 | 3.563 | 1,481,631,840 | 0 | 113,168 | 5.923 | plain |
| 602 | 651 | <code>J??W?QBWrc?</code> | 14 | 2 | 7.906 | 2.684 | 6,932,547,600 | 0 | 922,783 | 32.076 | plain |
| 603 | 529 | <code>J?K??KES&#92;K?</code> | 14 | 8 | 7.983 | 3.373 | 1,552,075,440 | 0 | 0 | 4.732 | plain |
| 604 | 766 | <code>J&#64;PCC?TI&#95;&#93;?</code> | 15 | 4 | 8.105 | 6.587 | 35,556,332,400 | 0 | 158,056 | 18.379 | plain |
| 605 | 174 | <code>J???GSSGMo&#95;</code> | 12 | 2 | 8.114 | 4.594 | 54,231,840 | 0 | 85,025 | 2.173 | plain |
| 606 | 515 | <code>J??OPCCQN&#96;?</code> | 13 | 1 | 8.160 | 3.252 | 1,465,158,720 | 0 | 742,244 | 17.507 | plain |
| 607 | 495 | <code>J??POH&#64;aJa?</code> | 13 | 1 | 8.748 | 3.448 | 1,167,417,120 | 0 | 0 | 2.371 | plain |
| 608 | 542 | <code>J????KM&#123;Vo?</code> | 15 | 48 | 8.842 | 4.391 | 1,644,044,820 | 0 | 418,800 | 10.766 | plain |
| 609 | 484 | <code>J??W?ObOtc?</code> | 13 | 1 | 8.911 | 4.108 | 1,044,342,240 | 0 | 129,259 | 6.078 | plain |
| 610 | 547 | <code>J??XO&#96;&#64;&#95;JA&#95;</code> | 13 | 1 | 8.959 | 6.545 | 1,836,094,800 | 0 | 7,276 | 4.254 | plain |
| 611 | 503 | <code>J?M??KPOjC?</code> | 13 | 1 | 9.041 | 5.156 | 1,187,821,440 | 0 | 0 | 1.893 | plain |
| 612 | 758 | <code>J&#64;??WaaRQY?</code> | 15 | 4 | 9.084 | 4.071 | 34,347,737,160 | 0 | 29,023 | 40.251 | plain |
| 613 | 426 | <code>J???GT?LLp?</code> | 13 | 2 | 9.086 | 3.726 | 655,614,000 | 0 | 923,977 | 20.961 | plain |
| 614 | 560 | <code>J???WWR&#91;DW?</code> | 14 | 4 | 9.142 | 5.377 | 2,376,973,920 | 0 | 20,677 | 4.164 | plain |
| 615 | 776 | <code>J&#64;??YEKs&#64;Y?</code> | 15 | 2 | 9.333 | 3.205 | 39,981,696,960 | 0 | 91,018 | 20.831 | plain |
| 616 | 556 | <code>J&#64;???&#91;MSdW?</code> | 14 | 4 | 9.371 | 5.322 | 2,320,719,120 | 0 | 7,432 | 4.384 | plain |
| 617 | 522 | <code>J?GQGOP&#95;JA&#95;</code> | 13 | 1 | 9.403 | 3.020 | 1,484,240,160 | 0 | 17,354 | 4.216 | plain |
| 618 | 692 | <code>J?C&#64;IGgTCF?</code> | 14 | 1 | 9.405 | 4.945 | 10,030,147,920 | 0 | 103,901 | 13.954 | plain |
| 619 | 428 | <code>J?Cg??ROtE?</code> | 13 | 2 | 9.595 | 6.889 | 685,321,680 | 0 | 116,575 | 5.408 | plain |
| 620 | 472 | <code>J???WgGWN&#96;?</code> | 13 | 2 | 9.659 | 5.073 | 907,586,160 | 0 | 326,227 | 8.871 | plain |
| 621 | 516 | <code>J?C?HDCYC&#96;&#95;</code> | 13 | 1 | 9.677 | 4.694 | 1,471,526,640 | 0 | 622,971 | 13.630 | plain |
| 622 | 526 | <code>J???WXodBE?</code> | 14 | 4 | 9.697 | 6.281 | 1,542,137,160 | 0 | 0 | 2.058 | plain |
| 623 | 327 | <code>J??Gh?&#95;Q&#91;b?</code> | 13 | 4 | 9.740 | 8.689 | 330,283,920 | 0 | 339,112 | 7.571 | plain |
| 624 | 768 | <code>JG?Wp&#64;EaSa?</code> | 15 | 4 | 9.760 | 8.846 | 35,743,901,400 | 0 | 0 | 3.905 | plain |
| 625 | 608 | <code>J??G&#95;iGWjE?</code> | 14 | 2 | 9.879 | 6.235 | 4,950,935,040 | 0 | 195,162 | 1.486 | memoized |
| 626 | 586 | <code>J??GHbA&#91;CU?</code> | 14 | 2 | 9.972 | 5.393 | 3,379,666,080 | 0 | 113,447 | 4.809 | plain |
| 627 | 642 | <code>J?K?GccOkI&#95;</code> | 14 | 2 | 10.008 | 3.423 | 6,664,551,360 | 0 | 2,531,364 | 5.314 | memoized |
| 628 | 740 | <code>J???GWwovc?</code> | 15 | 4 | 10.366 | 5.222 | 19,741,680,360 | 0 | 4,824,305 | 6.022 | memoized |
| 629 | 603 | <code>J??GOkUyF&#95;?</code> | 16 | 48 | 10.544 | 7.989 | 4,501,694,880 | 0 | 23,440 | 0.310 | memoized |
| 630 | 662 | <code>J??XAABYCe?</code> | 14 | 2 | 10.711 | 6.698 | 7,482,430,920 | 0 | 7,276 | 0.732 | memoized |
| 631 | 656 | <code>J??HaA&#64;TLQ?</code> | 14 | 2 | 11.019 | 7.183 | 7,198,932,240 | 0 | 3,160 | 0.879 | memoized |
| 632 | 723 | <code>J??AKWqMEW?</code> | 15 | 2 | 11.148 | 4.869 | 14,635,711,920 | 0 | 361,537 | 2.071 | memoized |
| 633 | 395 | <code>J??W?ObKeE?</code> | 13 | 2 | 11.254 | 8.856 | 541,169,520 | 0 | 122,933 | 0.902 | memoized |
| 634 | 691 | <code>J?C?&#64;KiTEK?</code> | 14 | 1 | 11.335 | 4.544 | 10,028,149,920 | 0 | 569,027 | 2.829 | memoized |
| 635 | 694 | <code>J?C&#96;?TS&#95;QK&#95;</code> | 14 | 1 | 11.412 | 5.274 | 10,044,067,200 | 0 | 200,278 | 1.987 | memoized |
| 636 | 684 | <code>J??G&#95;&#95;dWuS?</code> | 14 | 1 | 11.788 | 4.255 | 9,481,544,640 | 0 | 1,743,862 | 4.354 | memoized |
| 637 | 729 | <code>J?K?kDCPT&#64;?</code> | 14 | 1 | 11.856 | 6.263 | 15,578,879,040 | 0 | 0 | 1.020 | memoized |
| 638 | 514 | <code>J???GU?&#92;Jp?</code> | 14 | 12 | 11.915 | 4.142 | 1,450,638,720 | 0 | 1,841,687 | 4.018 | memoized |
| 639 | 701 | <code>J?CaCDGDTD?</code> | 14 | 1 | 11.958 | 6.165 | 10,790,283,120 | 0 | 11,424 | 1.130 | memoized |
| 640 | 849 | <code>J&#64;?GaIIXCU?</code> | 15 | 1 | 11.990 | 5.230 | 142,131,628,080 | 0 | 243,125 | 3.920 | memoized |
| 641 | 832 | <code>JB??WY&#64;gaX?</code> | 15 | 2 | 12.033 | 5.676 | 99,046,175,040 | 0 | 67,640 | 2.590 | memoized |
| 642 | 487 | <code>J??X?SoOSD&#95;</code> | 13 | 1 | 12.081 | 4.793 | 1,083,152,640 | 0 | 74,307 | 1.096 | memoized |
| 643 | 731 | <code>J&#64;PCC?RJ?&#93;?</code> | 15 | 8 | 12.094 | 9.427 | 17,881,093,440 | 0 | 147,423 | 0.784 | memoized |
| 644 | 882 | <code>J??HqIop&#64;q?</code> | 16 | 2 | 12.159 | 3.510 | 561,994,339,440 | 0 | 1,125,023 | 4.975 | memoized |
| 645 | 699 | <code>J???PLSeBK?</code> | 14 | 1 | 12.199 | 4.766 | 10,704,573,600 | 0 | 60,988 | 1.901 | memoized |
| 646 | 284 | <code>J????DDMdw?</code> | 13 | 6 | 12.233 | 7.127 | 173,305,440 | 0 | 133,029 | 0.992 | memoized |
| 647 | 784 | <code>JB?&#64;AY?Bg&#92;?</code> | 15 | 4 | 12.377 | 5.395 | 47,550,049,200 | 0 | 276,762 | 4.363 | memoized |
| 648 | 329 | <code>J??Gh?&#95;A&#93;b?</code> | 13 | 4 | 12.387 | 5.282 | 339,058,080 | 0 | 411,918 | 1.392 | memoized |
| 649 | 743 | <code>J??GP&#96;o&#96;uK?</code> | 15 | 4 | 12.445 | 5.421 | 20,307,398,160 | 0 | 967,771 | 2.181 | memoized |
| 650 | 460 | <code>J??G&#95;CdUFA?</code> | 13 | 1 | 12.566 | 9.901 | 815,727,360 | 0 | 22,436 | 0.558 | memoized |
| 651 | 512 | <code>J??G&#96;CCUN&#64;?</code> | 13 | 1 | 12.704 | 8.104 | 1,429,439,520 | 0 | 524,158 | 2.503 | memoized |
| 652 | 453 | <code>J???HrGKeG&#95;</code> | 14 | 8 | 12.726 | 8.685 | 772,690,920 | 0 | 76,373 | 0.337 | memoized |
| 653 | 643 | <code>J??W&#64;DAYcb?</code> | 14 | 2 | 12.959 | 7.223 | 6,682,226,400 | 0 | 5,688 | 1.370 | memoized |
| 654 | 617 | <code>J?C?&#64;TS&#96;bK?</code> | 14 | 2 | 12.993 | 6.443 | 5,015,760,480 | 0 | 226,375 | 1.415 | memoized |
| 655 | 242 | <code>J????CDMfw?</code> | 13 | 12 | 13.014 | 4.954 | 108,303,600 | 0 | 688,548 | 5.028 | memoized |
| 656 | 619 | <code>J?C&#96;?&#92;O&#95;IK&#95;</code> | 14 | 2 | 13.180 | 7.548 | 5,054,190,480 | 0 | 186,129 | 1.102 | memoized |
| 657 | 640 | <code>J?K??KPPlK?</code> | 14 | 2 | 13.245 | 5.287 | 6,436,384,800 | 0 | 3,484,926 | 7.369 | memoized |
| 658 | 590 | <code>JB&#95;??KEGY&#91;?</code> | 14 | 4 | 13.340 | 7.714 | 3,511,329,360 | 0 | 7,276 | 0.681 | memoized |
| 659 | 565 | <code>J??G&#95;&#95;FYFE?</code> | 14 | 4 | 13.353 | 9.562 | 2,489,984,640 | 0 | 1,217,421 | 2.076 | memoized |
| 660 | 492 | <code>J??GG&#95;bUDE?</code> | 13 | 1 | 13.401 | 7.372 | 1,135,134,000 | 0 | 7,342 | 0.811 | memoized |
| 661 | 821 | <code>J??HhjGqF&#95;?</code> | 17 | 32 | 13.613 | 6.684 | 92,143,587,360 | 0 | 104,190 | 0.622 | memoized |
| 662 | 682 | <code>J???WWR&#91;FW?</code> | 15 | 8 | 13.675 | 6.843 | 9,276,934,680 | 0 | 3,112,613 | 3.273 | memoized |
| 663 | 624 | <code>J??G&#95;DceVA?</code> | 14 | 2 | 13.842 | 5.109 | 5,139,053,760 | 0 | 370,171 | 1.590 | memoized |
| 664 | 271 | <code>J????KXXfo?</code> | 14 | 8 | 13.952 | 11.987 | 140,508,180 | 0 | 156,717 | 1.545 | memoized |
| 665 | 646 | <code>J???W&#95;SW&#94;Q?</code> | 14 | 2 | 14.049 | 5.448 | 6,850,390,560 | 0 | 4,701,778 | 9.932 | memoized |
| 666 | 763 | <code>J?C??&#92;oheK?</code> | 15 | 4 | 14.275 | 5.669 | 35,291,526,120 | 0 | 1,035,083 | 3.035 | memoized |
| 667 | 804 | <code>J?C?&#64;LgdeK?</code> | 15 | 2 | 14.345 | 5.744 | 67,455,510,480 | 0 | 1,601,265 | 5.174 | memoized |
| 668 | 650 | <code>J??XA?J&#91;CE&#95;</code> | 14 | 2 | 14.384 | 5.027 | 6,928,116,360 | 0 | 1,407,488 | 2.727 | memoized |
| 669 | 305 | <code>J???GWwOtc?</code> | 13 | 2 | 14.742 | 13.612 | 239,048,640 | 0 | 31,512 | 0.378 | memoized |
| 670 | 733 | <code>J???HrAFNC?</code> | 15 | 4 | 14.932 | 6.603 | 18,390,618,000 | 0 | 1,614,465 | 2.495 | memoized |
| 671 | 770 | <code>JBg??KEO&#91;K&#95;</code> | 15 | 8 | 15.005 | 10.139 | 39,371,967,120 | 0 | 2,098,290 | 2.574 | memoized |
| 672 | 437 | <code>J????C&#92;wbw?</code> | 14 | 12 | 15.172 | 11.453 | 742,557,960 | 0 | 783,730 | 2.369 | memoized |
| 673 | 681 | <code>J??OPCCqN&#96;?</code> | 14 | 2 | 15.470 | 9.582 | 9,441,874,560 | 0 | 3,807,260 | 7.966 | memoized |
| 674 | 866 | <code>JG??&#64;K&#93;Feo?</code> | 16 | 8 | 15.829 | 6.406 | 223,147,158,240 | 0 | 32,540,789 | 19.715 | memoized |
| 675 | 399 | <code>J????MA&#93;Jw?</code> | 14 | 24 | 15.908 | 10.558 | 562,388,220 | 0 | 312,182 | 1.438 | memoized |
| 676 | 734 | <code>J???Wj&#95;Wsw?</code> | 15 | 4 | 15.924 | 9.588 | 18,496,364,760 | 0 | 5,552 | 0.983 | memoized |
| 677 | 621 | <code>J???GYWWrc?</code> | 14 | 2 | 15.927 | 6.788 | 5,087,028,480 | 0 | 94,796 | 1.487 | memoized |
| 678 | 609 | <code>J??G&#95;aDWrS?</code> | 14 | 2 | 16.163 | 7.338 | 4,966,544,640 | 0 | 451,723 | 1.713 | memoized |
| 679 | 696 | <code>J&#64;??WhKYCE?</code> | 14 | 1 | 16.286 | 6.895 | 10,110,645,120 | 0 | 0 | 1.142 | memoized |
| 680 | 649 | <code>J??W?ObOvc?</code> | 14 | 2 | 16.798 | 12.406 | 6,896,394,000 | 0 | 1,903,091 | 5.571 | memoized |
| 681 | 781 | <code>J???WWR&#123;FW?</code> | 16 | 24 | 17.504 | 9.454 | 42,977,479,920 | 0 | 4,274,235 | 2.148 | memoized |
| 682 | 708 | <code>J??XQA&#64;SLA&#95;</code> | 14 | 2 | 17.853 | 9.141 | 11,865,040,800 | 0 | 1,258,226 | 2.900 | memoized |
| 683 | 773 | <code>J??PAUKSdG&#95;</code> | 15 | 2 | 18.017 | 9.755 | 39,750,156,000 | 0 | 3,318,529 | 4.160 | memoized |
| 684 | 847 | <code>J&#64;?GiIGWKU?</code> | 15 | 1 | 18.021 | 7.688 | 142,094,406,000 | 0 | 89,304 | 3.550 | memoized |
| 685 | 559 | <code>J??G&#95;&#96;cWsU?</code> | 14 | 4 | 18.136 | 13.041 | 2,383,424,880 | 0 | 667,691 | 1.582 | memoized |
| 686 | 353 | <code>J??G&#95;DcaRa?</code> | 13 | 2 | 18.425 | 17.374 | 429,692,160 | 0 | 58,831 | 0.439 | memoized |
| 687 | 771 | <code>J???xXOgIw?</code> | 15 | 2 | 18.857 | 6.772 | 39,988,496,880 | 0 | 89,864 | 2.709 | memoized |
| 688 | 850 | <code>J?KqAABb&#64;e?</code> | 16 | 8 | 19.044 | 6.986 | 141,920,607,060 | 0 | 247,017 | 1.202 | memoized |
| 689 | 509 | <code>J??G&#95;STwfG?</code> | 15 | 12 | 19.055 | 18.161 | 1,347,702,000 | 0 | 21,549 | 0.326 | memoized |
| 690 | 596 | <code>J???WGpqFa?</code> | 14 | 4 | 19.210 | 8.892 | 3,843,647,160 | 0 | 556,777 | 1.390 | memoized |
| 691 | 757 | <code>J?C??&#91;epf&#95;?</code> | 15 | 4 | 20.374 | 14.839 | 33,782,932,200 | 0 | 141,583 | 1.309 | memoized |
| 692 | 741 | <code>J?CgaABWCE&#95;</code> | 14 | 1 | 20.512 | 9.890 | 20,180,349,360 | 0 | 120,379 | 2.102 | memoized |
| 693 | 898 | <code>J&#95;?XP&#96;&#64;&#96;&#96;p?</code> | 16 | 2 | 20.520 | 7.608 | 1,004,283,416,280 | 0 | 342,170 | 6.055 | memoized |
| 694 | 698 | <code>J?C?&#64;LIdBK?</code> | 14 | 1 | 20.656 | 10.731 | 10,465,434,960 | 0 | 973,735 | 3.135 | memoized |
| 695 | 813 | <code>J??WrDceF??</code> | 16 | 16 | 20.885 | 20.115 | 70,657,975,860 | 0 | 0 | 0.500 | memoized |
| 696 | 652 | <code>J???WWRxF&#95;?</code> | 15 | 12 | 20.912 | 18.877 | 6,807,351,240 | 0 | 41,950 | 0.430 | memoized |
| 697 | 709 | <code>J???PgwpeK?</code> | 15 | 8 | 20.979 | 15.275 | 11,766,703,920 | 0 | 372,480 | 1.212 | memoized |
| 698 | 761 | <code>J??GhOoo&#93;D?</code> | 15 | 4 | 21.541 | 16.337 | 35,115,000,960 | 0 | 10,753,565 | 5.439 | memoized |
| 699 | 686 | <code>J??Gg?hoVa?</code> | 14 | 2 | 21.850 | 12.722 | 9,741,089,760 | 0 | 2,289,057 | 4.507 | memoized |
| 700 | 700 | <code>J??G&#64;LQeFC?</code> | 14 | 1 | 22.123 | 16.042 | 10,768,178,880 | 0 | 137,271 | 1.558 | memoized |
| 701 | 439 | <code>J??Gg&#64;&#96;aRa?</code> | 13 | 2 | 22.775 | 14.188 | 760,062,480 | 0 | 100,196 | 0.694 | memoized |
| 702 | 653 | <code>J??G&#95;acQrE?</code> | 14 | 2 | 23.174 | 10.092 | 7,021,044,480 | 0 | 231,120 | 1.832 | memoized |
| 703 | 673 | <code>J???WXoKuW?</code> | 15 | 8 | 23.175 | 19.684 | 8,604,326,520 | 0 | 2,924 | 0.800 | memoized |
| 704 | 688 | <code>J??GhR?KMA&#95;</code> | 14 | 2 | 23.613 | 17.253 | 9,776,392,800 | 0 | 1,717,754 | 2.301 | memoized |
| 705 | 476 | <code>J??GPb&#64;LeK?</code> | 15 | 16 | 23.627 | 21.566 | 989,396,580 | 0 | 223,622 | 0.609 | memoized |
| 706 | 837 | <code>JB??&#91;Cko?Y&#95;</code> | 15 | 2 | 23.984 | 16.376 | 102,192,589,200 | 0 | 756,992 | 3.817 | memoized |
| 707 | 605 | <code>J?Cg&#96;A?OyF?</code> | 14 | 4 | 24.159 | 15.873 | 4,670,053,560 | 0 | 28,876 | 1.259 | memoized |
| 708 | 762 | <code>J???&#96;YoRa&#91;?</code> | 15 | 4 | 24.428 | 12.114 | 35,112,468,480 | 0 | 265,360 | 3.341 | memoized |
| 709 | 772 | <code>J???Wxogaw?</code> | 15 | 2 | 25.395 | 19.174 | 39,990,953,520 | 0 | 60,676 | 2.646 | memoized |
| 710 | 888 | <code>JB?C&#64;WMBe&#64;&#95;</code> | 16 | 4 | 25.637 | 13.486 | 696,243,718,560 | 0 | 45,418,654 | 25.083 | memoized |
| 711 | 606 | <code>J&#64;??WWPWcX?</code> | 14 | 2 | 25.652 | 12.745 | 4,871,113,920 | 0 | 7,309 | 1.472 | memoized |
| 712 | 500 | <code>J&#64;???&#91;MDfO?</code> | 14 | 8 | 26.063 | 19.398 | 1,172,502,000 | 0 | 50,943 | 0.441 | memoized |
| 713 | 722 | <code>J?K?&#96;HE&#95;QK&#95;</code> | 14 | 1 | 26.410 | 18.163 | 14,421,720,960 | 0 | 179,830 | 2.663 | memoized |
| 714 | 601 | <code>J?CiAA?CxF?</code> | 14 | 4 | 26.948 | 15.260 | 4,437,508,920 | 0 | 117,802 | 1.331 | memoized |
| 715 | 783 | <code>J?K??&#96;FPtK?</code> | 15 | 4 | 27.215 | 15.383 | 45,752,825,760 | 0 | 17,661,496 | 20.818 | memoized |
| 716 | 728 | <code>J?OoS?RgAE&#95;</code> | 14 | 1 | 27.607 | 13.609 | 15,494,142,720 | 0 | 198,405 | 1.994 | memoized |
| 717 | 645 | <code>J???Wxa&#91;Cw?</code> | 15 | 4 | 28.162 | 11.793 | 6,839,713,200 | 0 | 253,280 | 1.503 | memoized |
| 718 | 659 | <code>J?C??&#91;esBK?</code> | 14 | 2 | 28.549 | 13.230 | 7,297,853,760 | 0 | 108,218 | 1.223 | memoized |
| 719 | 774 | <code>J??GhJG&#91;CU?</code> | 15 | 2 | 28.587 | 15.013 | 39,890,836,080 | 0 | 67,640 | 1.599 | memoized |
| 720 | 459 | <code>J???GWqUDE?</code> | 13 | 1 | 29.201 | 24.703 | 808,689,120 | 0 | 16,656 | 0.741 | memoized |
| 721 | 725 | <code>J??XCD&#95;QSd?</code> | 14 | 1 | 29.497 | 25.319 | 14,977,957,200 | 0 | 19,660 | 1.306 | memoized |
| 722 | 760 | <code>J?C?&#64;NGLeK?</code> | 15 | 4 | 29.958 | 17.286 | 33,917,821,560 | 0 | 1,897,745 | 3.661 | memoized |
| 723 | 842 | <code>J???ZbAN&#64;w?</code> | 16 | 8 | 30.149 | 21.172 | 139,850,719,680 | 0 | 263,842 | 4.126 | memoized |
| 724 | 737 | <code>J??WpL&#95;&#95;Io&#95;</code> | 15 | 4 | 30.517 | 20.209 | 18,887,444,280 | 0 | 166,963 | 1.127 | memoized |
| 725 | 612 | <code>J??G&#95;&#95;dQfE?</code> | 14 | 2 | 30.843 | 13.599 | 4,979,243,760 | 0 | 3,232,518 | 4.605 | memoized |
| 726 | 482 | <code>J???W&#95;SW&#92;Q?</code> | 13 | 1 | 31.320 | 20.636 | 1,035,238,560 | 0 | 725,572 | 3.053 | memoized |
| 727 | 481 | <code>J???W&#95;dWSo&#95;</code> | 13 | 1 | 31.438 | 19.286 | 1,035,165,120 | 0 | 672,901 | 2.077 | memoized |
| 728 | 844 | <code>J??aCr&#95;F&#95;&#123;?</code> | 16 | 8 | 31.811 | 22.652 | 139,558,485,480 | 0 | 276,762 | 2.418 | memoized |
| 729 | 687 | <code>J??Gg?hsVA?</code> | 14 | 2 | 32.200 | 22.138 | 9,773,416,080 | 0 | 712,617 | 2.836 | memoized |
| 730 | 732 | <code>J?Cg?dAWcB&#95;</code> | 14 | 1 | 32.752 | 15.281 | 18,200,634,720 | 0 | 3,622,196 | 6.341 | memoized |
| 731 | 613 | <code>J???Wck&#91;CY?</code> | 14 | 2 | 33.364 | 21.693 | 4,982,168,400 | 0 | 60,988 | 1.504 | memoized |
| 732 | 697 | <code>J?C?PHEcRK?</code> | 14 | 1 | 34.211 | 25.377 | 10,465,052,400 | 0 | 10,898 | 1.833 | memoized |
| 733 | 759 | <code>J&#64;???mgRa&#91;?</code> | 15 | 4 | 34.364 | 19.819 | 34,347,909,600 | 0 | 3,947,369 | 5.316 | memoized |
| 734 | 716 | <code>J??W?Ob&#91;eE?</code> | 14 | 1 | 37.049 | 21.228 | 13,855,991,520 | 0 | 2,455,129 | 7.334 | memoized |
| 735 | 555 | <code>J&#64;??WWRWCW&#95;</code> | 14 | 4 | 37.189 | 25.425 | 2,313,054,000 | 0 | 142,423 | 0.894 | memoized |
| 736 | 736 | <code>J???WdoZCY?</code> | 15 | 4 | 39.764 | 21.700 | 18,734,748,480 | 0 | 2,225,417 | 4.199 | memoized |
| 737 | 644 | <code>J??X&#64;AGOye?</code> | 14 | 2 | 40.408 | 26.641 | 6,894,342,720 | 0 | 1,273,372 | 2.880 | memoized |
| 738 | 573 | <code>J???GcLYFc?</code> | 14 | 2 | 41.618 | 32.880 | 2,818,309,680 | 0 | 963,874 | 2.550 | memoized |
| 739 | 789 | <code>J??xq&#64;G&#95;&#92;a?</code> | 16 | 4 | 42.267 | 35.205 | 51,695,256,360 | 0 | 257,013 | 1.455 | memoized |
| 740 | 387 | <code>J???W&#95;&#96;DNQ?</code> | 13 | 2 | 42.756 | 27.458 | 515,940,240 | 0 | 362,268 | 1.736 | memoized |
| 741 | 240 | <code>J????CD&#93;dw?</code> | 13 | 12 | 43.170 | 29.402 | 107,964,480 | 0 | 665,060 | 4.913 | memoized |
| 742 | 670 | <code>J?OsC?RIAE&#95;</code> | 14 | 2 | 43.546 | 30.614 | 7,782,465,840 | 0 | 175,118 | 1.119 | memoized |
| 743 | 706 | <code>J??GgOOw&#94;B?</code> | 15 | 24 | 44.024 | 17.220 | 10,934,103,960 | 0 | 9,584,276 | 5.867 | memoized |
| 744 | 721 | <code>J?K?Gdc&#95;aI&#95;</code> | 14 | 1 | 44.590 | 20.848 | 14,409,901,440 | 0 | 67,640 | 2.550 | memoized |
| 745 | 331 | <code>J??GgOOG&#94;B?</code> | 13 | 4 | 45.341 | 31.663 | 349,605,720 | 0 | 427,307 | 1.306 | memoized |
| 746 | 756 | <code>J??G&#95;&#96;cavE?</code> | 15 | 4 | 46.739 | 28.093 | 33,554,297,760 | 0 | 11,406,388 | 10.459 | memoized |
| 747 | 658 | <code>J?C?&#64;LEiAk?</code> | 14 | 2 | 47.670 | 42.764 | 7,296,513,360 | 0 | 29,500 | 1.122 | memoized |
| 748 | 679 | <code>J?Cg??RWuE?</code> | 14 | 2 | 48.237 | 22.333 | 9,099,013,200 | 0 | 1,413,823 | 4.643 | memoized |
| 749 | 281 | <code>J????LANDp?</code> | 13 | 6 | 50.087 | 35.632 | 169,984,800 | 0 | 129,493 | 0.901 | memoized |
| 750 | 663 | <code>J??GOd&#96;dfG?</code> | 15 | 2 | 50.355 | 44.739 | 7,601,904,960 | 0 | 878,555 | 2.813 | memoized |
| 751 | 610 | <code>J?C?PLEcBG&#95;</code> | 14 | 2 | 50.612 | 32.033 | 4,985,947,560 | 0 | 141,862 | 1.159 | memoized |
| 752 | 855 | <code>J??&#64;F?&#93;Faw?</code> | 16 | 12 | 51.924 | 41.398 | 158,338,166,400 | 0 | 1,829,272 | 7.069 | memoized |
| 753 | 846 | <code>J???baMbbW?</code> | 16 | 8 | 51.940 | 28.647 | 140,088,677,580 | 0 | 9,301,807 | 9.956 | memoized |
| 754 | 910 | <code>JG?XS&#64;PESK&#95;</code> | 16 | 1 | 52.262 | 14.515 | 1,999,285,749,600 | 0 | 101,381,885 | 50.543 | memoized |
| 755 | 808 | <code>J?C?&#64;TSheK?</code> | 15 | 2 | 52.589 | 37.526 | 70,594,452,000 | 0 | 3,568,242 | 7.360 | memoized |
| 756 | 678 | <code>J?Cg??ROvE?</code> | 14 | 2 | 55.112 | 22.785 | 9,065,717,040 | 0 | 4,620,480 | 8.196 | memoized |
| 757 | 871 | <code>J???WdobVW?</code> | 16 | 4 | 56.431 | 23.748 | 277,928,446,680 | 0 | 58,328,788 | 43.816 | memoized |
| 758 | 797 | <code>J&#64;???&#93;QRbW?</code> | 15 | 2 | 57.102 | 35.929 | 65,773,653,120 | 0 | 3,676,795 | 7.526 | memoized |
| 759 | 486 | <code>J??W?OqOtE?</code> | 13 | 1 | 57.541 | 37.152 | 1,083,009,120 | 0 | 198,401 | 1.397 | memoized |
| 760 | 631 | <code>J??GP&#95;qpUK?</code> | 15 | 4 | 59.119 | 33.770 | 5,607,196,440 | 0 | 286,060 | 1.308 | memoized |
| 761 | 806 | <code>J???WeoRRW?</code> | 15 | 2 | 59.177 | 36.836 | 67,319,331,600 | 0 | 842,138 | 6.567 | memoized |
| 762 | 600 | <code>J?Cg?ABSrE?</code> | 14 | 4 | 59.321 | 31.798 | 4,435,727,520 | 0 | 800,627 | 2.375 | memoized |
| 763 | 393 | <code>J???WggSLA&#95;</code> | 13 | 2 | 60.379 | 39.142 | 536,939,040 | 0 | 486,987 | 1.726 | memoized |
| 764 | 712 | <code>J???GcLyFc?</code> | 15 | 6 | 60.551 | 50.327 | 12,170,696,880 | 0 | 1,356,128 | 2.277 | memoized |
| 765 | 801 | <code>JL??WX&#64;&#95;&#95;X&#95;</code> | 15 | 4 | 60.614 | 45.202 | 66,710,428,800 | 0 | 52,038 | 2.056 | memoized |
| 766 | 332 | <code>J??GgOOW&#92;B?</code> | 13 | 4 | 64.164 | 59.024 | 349,928,640 | 0 | 200,378 | 0.959 | memoized |
| 767 | 544 | <code>J????C&#92;wfw?</code> | 15 | 72 | 67.146 | 61.101 | 1,759,407,080 | 0 | 3,982,058 | 4.935 | memoized |
| 768 | 786 | <code>J???xJ&#64;NEo?</code> | 16 | 4 | 67.878 | 48.558 | 50,317,871,160 | 0 | 4,127,055 | 6.271 | memoized |
| 769 | 835 | <code>J?KPAECOkI&#95;</code> | 15 | 2 | 67.957 | 37.178 | 101,722,345,920 | 0 | 12,706,532 | 10.553 | memoized |
| 770 | 615 | <code>J??GGdgWSc&#95;</code> | 14 | 2 | 69.051 | 36.598 | 5,012,798,160 | 0 | 1,077,053 | 2.033 | memoized |
| 771 | 825 | <code>J?K?IECSlI?</code> | 15 | 2 | 69.518 | 56.541 | 95,444,745,360 | 0 | 37,014 | 3.041 | memoized |
| 772 | 602 | <code>J??GgP&#96;WS&#96;&#95;</code> | 14 | 4 | 71.686 | 60.175 | 4,516,553,520 | 0 | 2,368,062 | 2.762 | memoized |
| 773 | 585 | <code>J?K??&#95;ePsM?</code> | 14 | 4 | 71.733 | 67.560 | 3,332,239,800 | 0 | 1,348,278 | 3.236 | memoized |
| 774 | 713 | <code>J??W&#64;DIWca&#95;</code> | 14 | 1 | 73.985 | 57.121 | 13,822,408,800 | 0 | 3,105,293 | 5.378 | memoized |
| 775 | 599 | <code>J???WgGwN&#96;?</code> | 14 | 6 | 74.017 | 44.593 | 4,002,478,080 | 0 | 951,611 | 2.333 | memoized |
| 776 | 316 | <code>J????KXxfo?</code> | 15 | 48 | 75.649 | 41.341 | 297,026,280 | 0 | 438,026 | 2.457 | memoized |
| 777 | 824 | <code>J??XAABar&#96;?</code> | 15 | 2 | 76.068 | 59.343 | 94,931,904,720 | 0 | 6,027,793 | 8.660 | memoized |
| 778 | 480 | <code>J????CD&#125;fw?</code> | 15 | 240 | 82.886 | 38.480 | 1,023,853,152 | 0 | 7,665,993 | 17.194 | memoized |
| 779 | 639 | <code>J?K??KUPdA&#95;</code> | 14 | 2 | 84.821 | 43.039 | 6,436,080,960 | 0 | 2,496,868 | 4.489 | memoized |
| 780 | 744 | <code>J???&#123;X&#95;&#91;CX?</code> | 15 | 4 | 86.367 | 57.049 | 21,983,233,560 | 0 | 497,375 | 1.417 | memoized |
| 781 | 870 | <code>J???ZaKKmW?</code> | 16 | 4 | 87.406 | 41.491 | 259,358,691,600 | 0 | 12,903,588 | 10.634 | memoized |
| 782 | 485 | <code>J??GQCpLEK?</code> | 14 | 2 | 89.048 | 72.000 | 1,095,444,960 | 0 | 83,700 | 0.804 | memoized |
| 783 | 826 | <code>J???zB&#95;FSw?</code> | 16 | 12 | 90.266 | 45.634 | 94,881,453,120 | 0 | 2,356,861 | 2.634 | memoized |
| 784 | 738 | <code>J&#64;?IGQ&#64;SLA&#95;</code> | 14 | 1 | 90.381 | 49.531 | 19,574,945,040 | 0 | 3,272,081 | 4.676 | memoized |
| 785 | 811 | <code>JK??WW&#96;ScX?</code> | 15 | 2 | 91.210 | 70.221 | 71,082,840,240 | 0 | 37,930 | 2.077 | memoized |
| 786 | 674 | <code>J??Gh?&#95;Q&#93;b?</code> | 14 | 2 | 96.198 | 49.562 | 8,780,517,600 | 0 | 9,024,198 | 15.470 | memoized |
| 787 | 557 | <code>J???Gu?XJp?</code> | 14 | 4 | 96.282 | 64.275 | 2,361,105,000 | 0 | 1,107,281 | 2.557 | memoized |
| 788 | 897 | <code>JG?XCDWESK&#95;</code> | 16 | 2 | 96.969 | 53.390 | 999,644,590,800 | 0 | 50,305,566 | 23.269 | memoized |
| 789 | 454 | <code>J????CL&#91;fw?</code> | 14 | 12 | 98.841 | 56.781 | 780,531,240 | 0 | 2,761,399 | 8.825 | memoized |
| 790 | 392 | <code>J???W&#95;SIVB?</code> | 13 | 2 | 103.451 | 83.459 | 536,453,280 | 0 | 763,711 | 2.259 | memoized |
| 791 | 794 | <code>J&#64;???&#91;URfO?</code> | 15 | 2 | 106.428 | 79.097 | 63,001,641,840 | 0 | 6,070,540 | 7.784 | memoized |
| 792 | 584 | <code>J?K??KPHeL?</code> | 14 | 4 | 108.423 | 58.488 | 3,329,714,160 | 0 | 3,849,382 | 5.529 | memoized |
| 793 | 896 | <code>JG?&#91;&#64;J?Egu?</code> | 16 | 2 | 108.990 | 84.818 | 998,914,173,360 | 0 | 2,803,166 | 14.059 | memoized |
| 794 | 879 | <code>JG?XCBCEou?</code> | 16 | 4 | 112.565 | 75.662 | 499,444,011,720 | 0 | 334,514 | 5.899 | memoized |
| 795 | 814 | <code>J???z&#64;ceSw?</code> | 16 | 4 | 114.570 | 65.460 | 74,693,563,440 | 0 | 2,374,083 | 5.284 | memoized |
| 796 | 677 | <code>J?Cg?&#64;BStE?</code> | 14 | 2 | 116.033 | 77.044 | 8,853,639,120 | 0 | 2,794,489 | 6.143 | memoized |
| 797 | 510 | <code>J??GgO&#96;SLA&#95;</code> | 13 | 1 | 116.074 | 97.371 | 1,360,383,120 | 0 | 804,297 | 2.440 | memoized |
| 798 | 680 | <code>J&#64;S??Ke&#95;QK&#95;</code> | 14 | 2 | 116.690 | 83.465 | 9,161,143,200 | 0 | 60,364 | 1.600 | memoized |
| 799 | 857 | <code>J???&#93;C&#123;NF&#95;?</code> | 17 | 16 | 119.666 | 78.074 | 178,948,488,120 | 0 | 13,514,529 | 8.988 | memoized |
| 800 | 647 | <code>J???W&#95;SYVB?</code> | 14 | 2 | 119.869 | 60.721 | 6,877,234,560 | 0 | 6,142,929 | 10.406 | memoized |
| 801 | 791 | <code>J?Cg?&#64;RguE?</code> | 15 | 4 | 121.892 | 72.433 | 62,884,696,080 | 0 | 9,258,262 | 14.435 | memoized |
| 802 | 675 | <code>J??Gh&#64;HST&#64;&#95;</code> | 14 | 2 | 123.892 | 74.045 | 8,813,760,480 | 0 | 5,397,703 | 6.294 | memoized |
| 803 | 932 | <code>JWOGOkUDcB&#95;</code> | 18 | 12 | 125.211 | 62.265 | 56,187,493,685,400 | 31,783,874,363,014 | 1,665,942,083 | 8.529 | projected |
| 804 | 750 | <code>JB???&#93;&#95;Bi&#91;?</code> | 15 | 6 | 125.963 | 120.161 | 30,554,607,120 | 0 | 3,104,948 | 3.868 | memoized |
| 805 | 793 | <code>J&#64;???&#92;QRdW?</code> | 15 | 2 | 133.948 | 66.812 | 62,956,507,920 | 32,754,973,212 | 2,014,350 | 0.826 | projected |
| 806 | 881 | <code>J??Y&#64;qa&#96;ao&#95;</code> | 16 | 2 | 134.973 | 79.774 | 559,152,027,840 | 270,236,779,712 | 4,346,954 | 0.990 | projected |
| 807 | 452 | <code>J????CL&#94;Fc?</code> | 14 | 12 | 141.759 | 75.209 | 776,775,240 | 502,082,202 | 331,575 | 0.707 | projected |
| 808 | 787 | <code>J???WxafF&#95;?</code> | 16 | 4 | 145.860 | 108.303 | 50,675,867,400 | 25,774,868,028 | 953,375 | 0.493 | projected |
| 809 | 792 | <code>J?CiC?RGu&#64;&#95;</code> | 15 | 4 | 149.769 | 81.449 | 62,904,480,000 | 32,727,418,200 | 4,189,176 | 0.996 | projected |
| 810 | 823 | <code>J?K?&#96;HEPcB&#95;</code> | 15 | 2 | 150.983 | 111.632 | 94,559,855,520 | 52,561,651,724 | 9,116,688 | 1.625 | projected |
| 811 | 777 | <code>J???OlgdfG?</code> | 15 | 2 | 151.333 | 59.687 | 40,109,933,520 | 19,251,868,464 | 1,026,698 | 0.596 | projected |
| 812 | 714 | <code>J??W?ObWuc?</code> | 14 | 1 | 161.092 | 78.690 | 13,830,098,880 | 7,244,805,640 | 1,449,152 | 0.907 | projected |
| 813 | 802 | <code>JG??xHW&#95;Ow&#95;</code> | 15 | 2 | 161.751 | 99.481 | 66,470,856,720 | 33,086,367,894 | 659,922 | 0.525 | projected |
| 814 | 641 | <code>J???W&#96;&#96;XSp?</code> | 14 | 2 | 163.169 | 96.495 | 6,640,776,240 | 3,654,108,852 | 1,414,308 | 0.645 | projected |
| 815 | 720 | <code>J??WPDOWcB&#95;</code> | 14 | 1 | 164.436 | 81.809 | 14,315,515,200 | 7,480,869,088 | 2,023,286 | 0.883 | projected |
| 816 | 807 | <code>J?C?&#64;LIdFK?</code> | 15 | 2 | 164.671 | 123.652 | 70,561,306,320 | 37,087,580,104 | 2,405,112 | 0.919 | projected |
| 817 | 718 | <code>J??W?ObSfE?</code> | 14 | 1 | 165.590 | 76.098 | 14,305,089,120 | 7,936,368,656 | 1,996,912 | 1.200 | projected |
| 818 | 805 | <code>J?C?&#64;Kipeg?</code> | 15 | 2 | 184.588 | 91.743 | 67,533,479,760 | 33,197,867,624 | 135,366 | 0.467 | projected |
| 819 | 843 | <code>J?CHAIQ&#95;rG&#95;</code> | 15 | 1 | 185.105 | 128.883 | 141,340,806,720 | 70,490,323,224 | 3,024,120 | 0.982 | projected |
| 820 | 780 | <code>J?CPAYAWK&#91;?</code> | 15 | 2 | 194.777 | 190.108 | 40,446,005,760 | 18,026,667,552 | 248,116 | 0.368 | projected |
| 821 | 432 | <code>J????CD&#93;fw?</code> | 14 | 24 | 195.512 | 81.322 | 719,802,300 | 519,033,526 | 1,599,990 | 2.514 | projected |
| 822 | 864 | <code>JB???&#91;MJeB?</code> | 16 | 12 | 211.346 | 143.213 | 210,045,875,280 | 119,887,199,600 | 31,863,229 | 1.434 | projected |
| 823 | 829 | <code>J??W?Pbguc?</code> | 15 | 2 | 215.645 | 151.574 | 98,046,989,760 | 52,178,102,788 | 1,620,336 | 0.887 | projected |
| 824 | 809 | <code>J?Ca&#64;PO&#96;kM?</code> | 15 | 2 | 222.067 | 185.673 | 70,614,584,400 | 35,286,218,112 | 496,014 | 0.576 | projected |
| 825 | 751 | <code>J??Gh?&#95;q&#93;b?</code> | 15 | 8 | 222.890 | 94.281 | 31,089,145,440 | 18,297,535,056 | 10,491,398 | 2.160 | projected |
| 826 | 911 | <code>J??ZCr&#95;EbG&#95;</code> | 17 | 8 | 223.858 | 140.007 | 2,101,552,369,320 | 1,011,279,319,658 | 4,372,704 | 1.007 | projected |
| 827 | 719 | <code>J??W?OqWuE?</code> | 14 | 1 | 230.050 | 128.018 | 14,314,521,600 | 7,554,176,504 | 329,970 | 0.627 | projected |
| 828 | 764 | <code>J?C??&#91;esFK?</code> | 15 | 4 | 235.773 | 122.734 | 35,295,989,160 | 18,499,075,930 | 835,896 | 0.510 | projected |
| 829 | 822 | <code>J?K??&#95;ePuM?</code> | 15 | 2 | 238.843 | 120.903 | 94,506,272,400 | 55,282,609,714 | 9,976,926 | 2.370 | projected |
| 830 | 852 | <code>JG??DC&#93;Faw?</code> | 16 | 12 | 243.966 | 228.960 | 154,815,286,440 | 82,324,623,578 | 396,112 | 0.601 | projected |
| 831 | 851 | <code>JG?&#64;E?&#92;F&#95;&#123;?</code> | 16 | 12 | 246.406 | 127.548 | 154,422,180,240 | 84,376,842,452 | 2,673,364 | 0.653 | projected |
| 832 | 890 | <code>J&#64;S?HDA&#96;&#91;J?</code> | 16 | 4 | 254.820 | 138.381 | 891,133,985,400 | 484,405,941,680 | 47,295,520 | 2.688 | projected |
| 833 | 845 | <code>J???zaKbB&#64;&#95;</code> | 16 | 8 | 269.013 | 162.910 | 140,063,245,740 | 71,081,787,652 | 5,169,298 | 0.723 | projected |
| 834 | 820 | <code>JB??XE?BYX?</code> | 15 | 2 | 278.792 | 228.891 | 92,189,624,160 | 48,405,945,500 | 784,450 | 0.797 | projected |
| 835 | 796 | <code>J&#64;??We&#95;RIY?</code> | 15 | 2 | 287.989 | 200.769 | 65,587,308,480 | 34,456,774,364 | 1,672,528 | 0.783 | projected |
| 836 | 894 | <code>J&#64;???lgbe&#91;?</code> | 16 | 2 | 305.756 | 208.720 | 993,696,150,720 | 546,649,137,700 | 20,928,477 | 2.608 | projected |
| 837 | 572 | <code>J????CL&#123;fw?</code> | 15 | 48 | 319.955 | 156.889 | 2,748,791,700 | 1,850,153,740 | 1,239,895 | 1.090 | projected |
| 838 | 798 | <code>J&#64;???&#91;UYE&#91;?</code> | 15 | 2 | 334.647 | 244.171 | 65,985,633,360 | 36,809,053,924 | 3,890,356 | 1.207 | projected |
| 839 | 785 | <code>J???ZDofCw?</code> | 16 | 8 | 370.607 | 323.377 | 48,452,208,600 | 23,297,442,996 | 405,064 | 0.440 | projected |
| 840 | 862 | <code>J?K?iI&#95;&#95;qH&#95;</code> | 15 | 1 | 371.696 | 205.651 | 203,309,919,360 | 102,057,015,828 | 8,953,766 | 1.525 | projected |
| 841 | 909 | <code>J&#64;?Gj&#64;Ca&#91;T?</code> | 16 | 1 | 390.212 | 228.497 | 1,988,445,012,480 | 1,050,131,714,752 | 47,135,932 | 3.351 | projected |
| 842 | 836 | <code>J&#95;K?GccOkI&#95;</code> | 15 | 2 | 391.668 | 252.727 | 101,765,194,080 | 50,894,662,852 | 3,702,624 | 1.108 | projected |
| 843 | 833 | <code>JB?GSECHaR?</code> | 15 | 2 | 399.057 | 364.757 | 99,113,479,920 | 46,857,190,940 | 56,332 | 0.487 | projected |
| 844 | 877 | <code>J&#64;???&#91;UyE&#91;?</code> | 16 | 4 | 406.748 | 251.713 | 476,324,384,880 | 258,364,980,308 | 9,774,930 | 1.318 | projected |
| 845 | 865 | <code>JB??&#64;?NBu&#91;?</code> | 16 | 12 | 409.028 | 248.160 | 216,069,415,920 | 128,913,372,298 | 38,498,592 | 2.379 | projected |
| 846 | 739 | <code>J&#64;S???fPsM?</code> | 15 | 12 | 423.464 | 262.380 | 19,599,022,800 | 10,763,591,196 | 131,162 | 0.369 | projected |
| 847 | 803 | <code>J??G&#95;&#95;dqfE?</code> | 15 | 2 | 429.396 | 225.818 | 67,129,471,680 | 36,533,722,730 | 3,559,924 | 1.247 | projected |
| 848 | 690 | <code>J??G&#96;HIWca&#95;</code> | 14 | 1 | 448.141 | 404.483 | 9,965,793,120 | 5,206,452,952 | 931,646 | 0.624 | projected |
| 849 | 863 | <code>JB?HKACQOV?</code> | 15 | 1 | 453.288 | 442.266 | 204,515,670,720 | 97,187,739,908 | 351,430 | 0.747 | projected |
| 850 | 816 | <code>J?K??LETdB?</code> | 15 | 2 | 493.807 | 352.787 | 88,597,678,800 | 48,983,903,408 | 12,189,288 | 1.757 | projected |
| 851 | 874 | <code>J?KPADA&#96;&#91;J?</code> | 16 | 8 | 495.662 | 436.735 | 356,952,279,480 | 196,920,850,716 | 21,453,008 | 1.799 | projected |
| 852 | 831 | <code>JGc??KUHeA&#95;</code> | 15 | 2 | 496.025 | 482.035 | 98,621,868,960 | 48,987,570,902 | 2,049,490 | 0.743 | projected |
| 853 | 920 | <code>JG??&#64;K&#93;uC&#123;?</code> | 17 | 4 | 520.195 | 268.717 | 7,184,835,360,840 | 3,995,303,737,176 | 96,142,974 | 3.657 | projected |
| 854 | 856 | <code>J??EEGyN&#64;w?</code> | 17 | 24 | 529.107 | 313.862 | 175,987,539,000 | 88,965,041,480 | 2,188,188 | 0.573 | projected |
| 855 | 799 | <code>J&#64;???lgRc&#91;?</code> | 15 | 2 | 555.948 | 412.887 | 66,020,464,560 | 35,118,845,120 | 491,878 | 0.663 | projected |
| 856 | 775 | <code>J???hZGo&#96;g&#95;</code> | 15 | 2 | 561.025 | 550.473 | 40,054,463,760 | 19,222,636,036 | 1,148,589 | 0.563 | projected |
| 857 | 746 | <code>J???Xb&#64;LMQ?</code> | 15 | 8 | 588.345 | 582.960 | 23,603,768,400 | 13,032,254,532 | 5,449,500 | 0.909 | projected |
| 858 | 795 | <code>J?Cg??RovE?</code> | 15 | 4 | 611.437 | 438.162 | 64,249,619,040 | 34,986,267,278 | 2,445,132 | 0.959 | projected |
| 859 | 769 | <code>J&#64;S???FHuM?</code> | 15 | 6 | 611.982 | 541.310 | 39,067,831,440 | 22,338,289,284 | 8,036,870 | 1.692 | projected |
| 860 | 840 | <code>J&#64;??WhgRCE&#95;</code> | 15 | 1 | 617.118 | 301.202 | 132,053,474,880 | 69,818,578,764 | 3,857,486 | 1.267 | projected |
| 861 | 715 | <code>J??X&#64;Q?Oyd?</code> | 14 | 1 | 647.296 | 532.819 | 13,857,935,760 | 7,140,317,920 | 482,350 | 0.690 | projected |
| 862 | 790 | <code>J&#64;S??KePcB&#95;</code> | 15 | 4 | 675.400 | 521.051 | 58,798,849,800 | 32,145,091,232 | 4,985,762 | 1.064 | projected |
| 863 | 916 | <code>J??JeGwMCH&#95;</code> | 17 | 4 | 683.124 | 450.327 | 4,180,164,445,800 | 2,104,947,280,658 | 20,155,365 | 1.680 | projected |
| 864 | 904 | <code>JB??&#92;?L&#95;iW&#95;</code> | 16 | 2 | 702.733 | 465.325 | 1,391,853,046,080 | 729,493,862,420 | 53,688,444 | 2.733 | projected |
| 865 | 648 | <code>J???Wh&#96;YC&#96;&#95;</code> | 14 | 2 | 729.222 | 426.839 | 6,881,285,760 | 3,787,149,268 | 2,326,835 | 0.818 | projected |
| 866 | 853 | <code>J&#64;??E&#95;mRc&#91;?</code> | 16 | 12 | 756.873 | 453.418 | 158,596,235,640 | 81,512,626,920 | 262,324 | 0.495 | projected |
| 867 | 735 | <code>J???WxoWcW&#95;</code> | 15 | 4 | 759.441 | 685.770 | 18,732,621,600 | 9,528,896,346 | 1,068,337 | 0.455 | projected |
| 868 | 782 | <code>J?K??lEPd&#64;&#95;</code> | 15 | 4 | 766.308 | 617.575 | 45,749,326,560 | 25,293,926,186 | 7,146,823 | 1.093 | projected |
| 869 | 834 | <code>J??W?OqovE?</code> | 15 | 2 | 775.860 | 656.893 | 101,064,314,640 | 56,007,196,526 | 5,461,967 | 1.541 | projected |
| 870 | 891 | <code>JL??Y?LBSD&#95;</code> | 16 | 4 | 778.380 | 540.050 | 916,105,205,640 | 478,287,807,466 | 13,323,916 | 1.569 | projected |
| 871 | 830 | <code>J?LACAO&#64;xM?</code> | 15 | 2 | 803.251 | 589.385 | 98,539,204,560 | 48,990,502,844 | 1,487,866 | 0.723 | projected |
| 872 | 800 | <code>J&#64;??Wx&#95;RCD&#95;</code> | 15 | 2 | 811.952 | 767.881 | 66,026,074,560 | 35,038,846,722 | 2,972,517 | 0.840 | projected |
| 873 | 921 | <code>JG?e?s&#91;FCB&#95;</code> | 17 | 4 | 889.601 | 623.145 | 7,481,000,006,040 | 4,051,894,814,040 | 97,960,151 | 2.914 | projected |
| 874 | 604 | <code>J??GgOOW&#94;B?</code> | 14 | 4 | 923.664 | 776.345 | 4,636,076,040 | 2,678,550,000 | 591,114 | 0.599 | projected |
| 875 | 902 | <code>J?K??&#96;FheM?</code> | 16 | 2 | 929.818 | 682.466 | 1,385,615,053,680 | 795,208,683,804 | 96,028,243 | 6.147 | projected |
| 876 | 858 | <code>J?K?GdDXCD&#95;</code> | 15 | 1 | 943.268 | 478.571 | 183,301,059,600 | 101,707,396,568 | 21,317,512 | 3.115 | projected |
| 877 | 887 | <code>J?K??&#96;F&#96;vK?</code> | 16 | 4 | 974.699 | 509.964 | 690,777,293,640 | 396,076,432,292 | 22,969,068 | 2.648 | projected |
| 878 | 928 | <code>JW??A?&#94;Fs&#123;?</code> | 18 | 48 | 1,002.430 | 675.539 | 14,002,989,593,280 | 8,625,170,344,204 | 1,081,678,517 | 7.382 | projected |
| 879 | 848 | <code>J&#64;?IGiHWCS&#95;</code> | 15 | 1 | 1,042.720 | 1,038.170 | 142,098,865,200 | 67,055,447,500 | 320,348 | 0.611 | projected |
| 880 | 915 | <code>JG?aooW&#96;&#91;J?</code> | 17 | 8 | 1,109.670 | 623.826 | 3,743,037,849,480 | 2,029,586,589,210 | 44,291,676 | 1.797 | projected |
| 881 | 818 | <code>J?K??KPXeL?</code> | 15 | 2 | 1,183.330 | 993.467 | 91,603,350,240 | 53,481,304,504 | 18,313,560 | 3.226 | projected |
| 882 | 873 | <code>J?K??&#95;epuM?</code> | 16 | 8 | 1,250.560 | 650.617 | 356,650,122,840 | 212,005,784,504 | 26,902,022 | 2.285 | projected |
| 883 | 868 | <code>JG??&#64;LWFc&#123;?</code> | 16 | 8 | 1,442.080 | 1,260.770 | 233,275,427,400 | 134,894,441,944 | 8,176,426 | 1.156 | projected |
| 884 | 884 | <code>JB?&#64;?&#91;MRCB&#95;</code> | 16 | 4 | 1,600.400 | 1,039.530 | 650,540,649,840 | 373,204,339,704 | 48,515,747 | 2.701 | projected |
| 885 | 839 | <code>J?CgaAB&#95;r&#64;&#95;</code> | 15 | 2 | 1,682.390 | 1,158.290 | 128,906,232,000 | 67,126,286,556 | 5,301,408 | 1.275 | projected |
| 886 | 878 | <code>J&#64;???lMbfO?</code> | 16 | 4 | 1,712.210 | 1,310.140 | 476,502,005,280 | 248,686,675,616 | 1,570,789 | 0.847 | projected |
| 887 | 742 | <code>J???OkeqFg?</code> | 15 | 4 | 1,781.230 | 1,427.240 | 19,878,401,160 | 10,103,297,090 | 268,683 | 0.388 | projected |
| 888 | 869 | <code>J&#64;S?HECOkI&#95;</code> | 15 | 1 | 1,907.930 | 1,853.180 | 259,187,892,000 | 128,747,812,848 | 4,659,390 | 1.384 | projected |
| 889 | 754 | <code>J???W&#95;Sw&#94;Q?</code> | 15 | 6 | 1,922.620 | 1,736.310 | 32,354,894,160 | 19,422,278,650 | 9,094,859 | 1.889 | projected |
| 890 | 907 | <code>JW?GiQOAgi&#95;</code> | 16 | 2 | 2,073.830 | 1,101.900 | 1,440,969,596,160 | 729,090,471,688 | 20,900,696 | 2.281 | projected |
| 891 | 893 | <code>J&#64;??AdMbdW?</code> | 16 | 2 | 2,094.900 | 2,061.730 | 952,356,413,520 | 495,722,182,492 | 3,653,152 | 1.412 | projected |
| 892 | 892 | <code>J&#64;???&#92;QjE&#91;?</code> | 16 | 2 | 2,153.750 | 1,338.450 | 951,983,919,600 | 515,811,907,128 | 26,991,510 | 2.860 | projected |
| 893 | 875 | <code>JB??&#64;?NRc&#93;?</code> | 16 | 6 | 2,255.660 | 1,334.100 | 433,515,262,320 | 259,741,955,064 | 46,541,517 | 3.188 | projected |
| 894 | 926 | <code>JW?G&#95;KXPkq?</code> | 17 | 4 | 2,257.170 | 1,831.450 | 10,218,993,531,240 | 5,514,828,553,568 | 220,187,628 | 5.593 | projected |
| 895 | 922 | <code>JG?i&#95;oW&#95;&#123;J?</code> | 17 | 4 | 2,299.100 | 1,384.670 | 7,486,079,870,640 | 4,066,972,785,112 | 125,891,612 | 3.308 | projected |
| 896 | 819 | <code>J?K??&#96;FXcM?</code> | 15 | 2 | 2,299.780 | 1,489.400 | 91,654,111,440 | 51,183,653,928 | 2,545,560 | 1.235 | projected |
| 897 | 827 | <code>J??W?Obovc?</code> | 15 | 2 | 2,304.690 | 2,087.340 | 97,684,384,560 | 53,971,854,332 | 3,178,991 | 1.314 | projected |
| 898 | 900 | <code>J?K?IEDSlI?</code> | 16 | 2 | 2,325.070 | 1,670.910 | 1,344,500,633,520 | 736,793,801,360 | 105,071,598 | 5.266 | projected |
| 899 | 861 | <code>J?KCAGUPdA&#95;</code> | 15 | 1 | 2,423.840 | 2,063.960 | 197,157,918,720 | 98,407,191,828 | 3,293,660 | 1.100 | projected |
| 900 | 906 | <code>JB?cAOMBcB&#95;</code> | 16 | 2 | 2,434.610 | 1,556.380 | 1,434,410,859,360 | 757,461,629,892 | 41,962,212 | 2.585 | projected |
| 901 | 872 | <code>J&#64;S???FhuM?</code> | 16 | 12 | 2,496.330 | 1,749.340 | 295,420,221,600 | 171,792,713,752 | 49,611,661 | 3.195 | projected |
| 902 | 880 | <code>J??GjQoQcg&#95;</code> | 16 | 2 | 2,505.210 | 2,138.100 | 558,317,081,280 | 270,470,293,208 | 3,493,978 | 1.129 | projected |
| 903 | 924 | <code>J?A&#94;?oWWZB?</code> | 18 | 32 | 2,692.470 | 2,195.580 | 8,339,170,710,900 | 4,291,758,600,784 | 21,293,795 | 1.463 | projected |
| 904 | 854 | <code>J&#64;???&#94;OJe&#91;?</code> | 16 | 12 | 2,745.980 | 2,723.980 | 158,614,641,360 | 85,463,408,564 | 6,184,481 | 0.895 | projected |
| 905 | 912 | <code>JL??WWKO&#123;F?</code> | 17 | 24 | 2,927.150 | 2,050.780 | 2,248,993,952,520 | 1,249,278,154,540 | 73,054,474 | 1.825 | projected |
| 906 | 886 | <code>J?K??KPpnK?</code> | 16 | 4 | 2,991.340 | 1,782.780 | 690,490,444,320 | 408,974,732,114 | 108,568,357 | 6.047 | projected |
| 907 | 929 | <code>J&#95;CaKOKKXd?</code> | 17 | 2 | 3,039.410 | 2,662.610 | 15,033,607,222,320 | 7,844,144,517,096 | 110,285,946 | 3.765 | projected |
| 908 | 885 | <code>J??F?w&#91;NEB?</code> | 17 | 24 | 3,281.400 | 2,423.000 | 648,614,343,300 | 327,231,767,460 | 23,351,353 | 0.996 | projected |
| 909 | 889 | <code>J??&#64;F?&#93;Few?</code> | 17 | 24 | 3,448.910 | 1,750.900 | 693,164,840,700 | 378,630,864,418 | 27,960,527 | 1.327 | projected |
| 910 | 828 | <code>J??W?ObsfE?</code> | 15 | 2 | 3,575.550 | 2,572.520 | 98,000,780,400 | 54,159,182,712 | 9,275,545 | 1.896 | projected |
| 911 | 876 | <code>JG?&#64;Io&#91;FCD&#95;</code> | 16 | 4 | 3,580.610 | 3,361.620 | 466,775,979,120 | 258,066,537,616 | 13,783,446 | 1.367 | projected |
| 912 | 817 | <code>J?K??KPPnK?</code> | 15 | 2 | 3,612.530 | 2,396.270 | 91,280,395,200 | 53,165,983,464 | 17,115,020 | 3.320 | projected |
| 913 | 908 | <code>JG??&#64;LWfc&#123;?</code> | 17 | 16 | 4,576.290 | 3,334.110 | 1,870,144,944,420 | 1,088,077,823,434 | 44,459,053 | 2.128 | projected |
| 914 | 934 | <code>J&#95;QO&#95;&#95;fIpU?</code> | 18 | 4 | 5,084.100 | 4,681.470 | 120,015,859,461,480 | 65,943,006,171,144 | 1,099,624,869 | 8.944 | projected |
| 915 | 913 | <code>JB?K&#64;GJ&#96;IS&#95;</code> | 16 | 1 | 5,200.120 | 3,998.440 | 2,785,380,101,520 | 1,466,073,390,880 | 87,971,568 | 4.561 | projected |
| 916 | 931 | <code>JW?I&#95;STDSP&#95;</code> | 17 | 2 | 5,541.390 | 4,149.640 | 21,033,482,517,840 | 11,372,066,668,084 | 525,543,214 | 9.034 | projected |
| 917 | 883 | <code>J&#64;S???f&#96;uM?</code> | 16 | 6 | 6,145.080 | 4,427.870 | 592,452,033,360 | 334,116,342,724 | 27,643,013 | 2.526 | projected |
| 918 | 930 | <code>J&#95;??AMwN&#96;&#123;?</code> | 18 | 24 | 6,254.120 | 4,891.480 | 19,233,961,919,640 | 11,106,769,780,162 | 249,412,936 | 3.573 | projected |
| 919 | 914 | <code>JB??&#64;&#64;Mbs&#93;?</code> | 17 | 12 | 7,025.820 | 5,859.020 | 3,489,329,474,640 | 2,097,408,772,204 | 252,349,799 | 6.224 | projected |
| 920 | 895 | <code>J&#64;?GbHCakT?</code> | 16 | 2 | 7,191.990 | 5,715.370 | 994,228,828,320 | 522,103,337,132 | 13,478,494 | 1.700 | projected |
| 921 | 838 | <code>J?Cg?&#64;BcvE?</code> | 15 | 2 | 7,367.550 | 6,467.520 | 125,389,627,680 | 68,163,730,852 | 10,789,896 | 2.419 | projected |
| 922 | 905 | <code>JW?G&#95;LWESK&#95;</code> | 16 | 2 | 8,512.590 | 7,920.210 | 1,399,032,798,360 | 702,705,028,152 | 5,552,814 | 1.390 | projected |
| 923 | 933 | <code>JW?GOkUQ&#91;k?</code> | 18 | 8 | 8,825.190 | 4,410.530 | 82,016,321,518,920 | 46,282,022,516,740 | 2,736,274,624 | 16.433 | projected |
| 924 | 919 | <code>JB??&#64;?Nbu&#91;?</code> | 17 | 6 | 8,854.490 | 7,293.140 | 6,960,057,852,720 | 4,176,088,697,302 | 603,566,198 | 13.921 | projected |
| 925 | 860 | <code>J?K?IES&#96;RC&#95;</code> | 15 | 1 | 10,518.300 | 10,300.000 | 197,025,592,080 | 97,993,663,288 | 2,624,710 | 1.080 | projected |
| 926 | 859 | <code>J??XAQBWKc&#95;</code> | 15 | 1 | 21,366.500 | 11,019.700 | 195,997,249,200 | 102,936,281,696 | 20,780,844 | 2.445 | projected |
| 927 | 918 | <code>JWDC?SIDWj?</code> | 17 | 8 | 50,122.400 | 46,694.000 | 5,407,587,713,760 | 2,937,696,950,000 | 129,007,376 | 5.504 | projected |
| 928 | 925 | <code>JB??WYBJME?</code> | 17 | 4 | 60,589.100 | 60,191.400 | 10,176,861,382,320 | 5,694,268,081,268 | 548,192,680 | 10.409 | projected |
| 929 | 903 | <code>J?K?kDDPT&#64;&#95;</code> | 16 | 2 | 68,949.400 | 67,340.400 | 1,386,101,779,920 | 761,614,654,744 | 106,123,912 | 6.791 | projected |
| 930 | 936 | <code>Jk???&#123;&#93;J&#96;&#91;?</code> | 19 | 48 | 72,703.600 | 70,396.200 | 169,667,159,702,880 | 96,203,449,465,662 | 1,443,942,346 | 7.175 | projected |
| 931 | 901 | <code>JB??&#91;?LJUD?</code> | 16 | 2 | 76,591.900 | 75,049.100 | 1,350,873,775,440 | 707,554,688,528 | 15,191,283 | 4.122 | projected |
| 932 | 917 | <code>JG??DC&#93;VC&#123;?</code> | 17 | 6 | 77,351.200 | 73,164.400 | 4,786,816,601,520 | 2,652,881,350,956 | 68,409,460 | 5.755 | projected |
| 933 | 935 | <code>JW??ww&#91;O&#123;w?</code> | 19 | 72 | 95,483.600 | 94,472.000 | 155,340,126,225,080 | 89,994,036,763,668 | 4,890,081,696 | 11.297 | projected |
| 934 | 927 | <code>JB?&#95;WYB&#95;qP&#95;</code> | 17 | 4 | 99,180.600 | 70,216.800 | 10,474,530,175,920 | 5,886,013,859,010 | 500,960,137 | 11.723 | projected |
| 935 | 923 | <code>J&#95;CaCWKKhd?</code> | 17 | 4 | 112,497.000 | 80,600.700 | 7,516,799,395,200 | 3,908,892,852,552 | 39,314,834 | 4.986 | projected |
| 936 | 899 | <code>JL????NRs&#93;?</code> | 17 | 48 | 132,294.000 | 110,211.000 | 1,119,146,905,500 | 659,375,809,274 | 90,903,682 | 3.376 | projected |

</details>
<!-- end generated stopping-type table -->

## Controls

**[Exact computation]** A fresh projected-prefix traversal from the empty order reproduced the upper bound and all three census totals for every one of the 936 types. The 133 types initially checked by this method also reproduced every integer field of their original records, including the counts from partitioned searches. Across the uniform replay, proper prefixes certified 452,535,064,743,650 pairs and 18,472,039,646 reached terminal refinement. [Full replay](logs/s7_prefix11_projected_replay.tsv)

**[Computation]** The uniform replay took 489.95 native CPU-seconds in total. The 803 types originally checked by plain or memoized traversal used an `-O3` build. The remaining 133 used a fresh `-O2` build. Each type started with an empty cache and an unrestricted first edge. [Per-type replay times](logs/s7_prefix11_projected_replay.tsv)

**[Exact computation]** A second full census reproduced the committed TSV byte for byte. [Census output](logs/s7_prefix11_census.tsv)

**[Exact computation]** Plain and memoized traversal reproduce the accepted ten-vertex counts for labelled orders, prefix orbits, intersections and refinements on ten complete rows. They include 2,772 terminal refinements. The five-cycle control gives the refined value $70/32$ and a direct continuation of $68/32$. All three fail-fast traversals also return a candidate independently confirmed by the packed checker. Complete projected and plain traversals give identical candidate records on $C_5$ (seven), $C_5\sqcup K_2$ (zero), and $C_5$ with a two-edge pendant path (nine). The last graph admits 148 proper-prefix certificates. [Control log](logs/s7_prefix11_controls.log) · [Accepted ten-vertex rows](logs/s7_prefix10_all.log)

**[Exact computation]** In type 5, take the edge indices $(5,7,4,0,2,1,10,3,9)$ and intersection mask 64. After seven edges the coarse average is $1064/512$ and the projected bound is $962/512$. At the terminal prefix the coarse average is $2102/1024$ and the exact common-list refinement gives $1912/1024$. Both programs reproduce the values. This is one of the terminal coarse crossings covered earlier by a proper-prefix certificate. [Fixed control](logs/s7_prefix11_controls.log)

**[Exact computation]** On eleven-vertex types 1, 5, 61, 279, 778, 730 and 753, a separate memoized run reproduced all integer fields of the plain runs. Type 778 exercises 8,941,645 logical visits with zero terminal refinements. Type 753 exercises 176,581,671 visits. [Memoized replays](logs/s7_prefix11_memo_replay.tsv) · [Plain results](logs/s7_prefix11_check.tsv)

**[Computation]** On 2,240 additional sampled prefixes across fourteen eleven-vertex types, the native and packed implementations agree on all 4,634 terminal and 4,634 proper-prefix numerators, including eighteen terminal values that required the projected-tail recurrence. The comparison includes both nineteen-edge types. [Comparison log](logs/s7_prefix11_compare.log)

**[Computation]** For 2,270 sampled proper prefixes across ten types, Python explicitly scored every candidate on each request input. Its proper-prefix numerators all matched C++. The proper bound was at most two on 1,772 samples. Across all 4,734 sampled descendant pairs the optimized terminal average was at most the proper bound. The comparison includes both nineteen-edge types. [Projection comparisons](logs/s7_prefix11_projection_compare.log)

**[Exact computation]** An optional checkpoint splits a type by its canonical first edge. Every canonical prefix has exactly one such edge. Fixing it selects an entire branch at the root, and the same search and counts apply below that branch. The driver checks the summed labelled orders, prefix orbits and intersections against the independent census before emitting a type result. It stores each finished branch atomically with the graph6, first edge and a cache directory keyed by the executable digest.

**[Exact computation]** The fifteen first-edge branches for types 1, 5 and 61 reproduced all integer fields of the unrestricted runs, including visits and 52,184 refinements. A second run from the complete cache reproduced its TSV byte for byte. A cache missing first edge 4 of type 61 recovered that branch and again matched all integer fields. [First-edge replay](logs/s7_prefix11_root_replay.tsv)

**[Exact computation]** A selected first edge can also be split by the next edge, up to the stabilizer of the first. Every eleven-vertex stop requires more than two endpoints, so every qualifying prefix has a second edge. The counts add across these subtrees. If $k>0$ of them are nonempty, their visit counts include the common first edge $k$ times, so the combined visit count subtracts $k-1$. Splitting first edge 0 in types 1 and 5 and first edge 4 in type 61 gave sixteen second-edge branches. All three combined rows again matched every integer field. [Partitioned replays](logs/s7_prefix11_root_replay.tsv)

## Reproduction

Run these commands from this directory. The census and the integer counts are deterministic. The CPU columns are measurements of the host running the checker.

```sh
run_dir=$(mktemp -d)
c++ -std=c++17 -O3 -mpopcnt -Wall -Wextra -Werror s7_prefix11.cpp -o "$run_dir/prefix11"
python3 -IB s7_prefix11.py census > "$run_dir/census.tsv"
cmp logs/s7_prefix11_census.tsv "$run_dir/census.tsv"
python3 -IB s7_prefix11.py controls --binary "$run_dir/prefix11"
python3 -IB s7_prefix11.py compare --binary "$run_dir/prefix11" --samples 24 \
    --types 1 3 40 200 450 700 900 934 935 936
python3 -IB s7_prefix11.py compare --binary "$run_dir/prefix11" --samples 500 --types 5 19 61 108
python3 -IB s7_prefix11.py compare-projection --binary "$run_dir/prefix11" --samples 45 \
    --types 1 753 810 888 935 936
python3 -IB s7_prefix11.py compare-projection --binary "$run_dir/prefix11" --samples 500 \
    --types 5 19 61 108
python3 -IB s7_prefix11.py pilot --binary "$run_dir/prefix11" --census "$run_dir/census.tsv" \
    --samples 500 > "$run_dir/pilot.tsv"
```

The pilot and the exhaustive run both accept `--types` for selected census numbers and `--shard I K` to distribute an ordered list among workers. `--pilot-order` takes a pilot TSV and orders the selected graphs by the projected cost of the pruned checker. `--skip-done` accepts previous result tables from the same mode. Each fully checked graph gets a row with its certified upper bound.

The following replay checks three cheap types in each of the plain and projected-prefix traversals. Types 780, 739 and 742 each took under 0.4 native CPU-seconds in the original projected-prefix run. The companion replay log for types 1, 5 and 61 uses a separate build with `-fsanitize=undefined -fno-sanitize-recover=all`. [Fresh integer counts](logs/s7_prefix11_replay.tsv)

```sh
python3 -IB s7_prefix11.py check --binary "$run_dir/prefix11" --types 1 5 61 > "$run_dir/fresh.tsv"
python3 -IB s7_prefix11.py check --binary "$run_dir/prefix11" --projected-prefix \
    --types 780 739 742 > "$run_dir/fresh-projected.tsv"
python3 -IB s7_prefix11.py check --binary "$run_dir/prefix11" --memoize \
    --types 1 5 61 279 778 730 753 > "$run_dir/memoized.tsv"
python3 -IB s7_prefix11.py check --binary "$run_dir/prefix11" --root-cache "$run_dir/roots" \
    --types 1 5 61 > "$run_dir/roots.tsv"
python3 -IB s7_prefix11.py check --binary "$run_dir/prefix11" --root-cache "$run_dir/pair-roots" \
    --types 61 --split-first 4 > "$run_dir/second-edges.tsv"
awk 'FNR == 1 && NR != 1 {next} {print}' "$run_dir/fresh.tsv" "$run_dir/fresh-projected.tsv" \
    | cut -f1-8,10- | LC_ALL=C sort > "$run_dir/fresh.counts"
awk -F '\t' 'NR == 1 || $1 ~ /^(1|5|61|780|739|742)$/' logs/s7_prefix11_check.tsv \
    | cut -f1-8,10- | LC_ALL=C sort > "$run_dir/expected.counts"
cmp "$run_dir/expected.counts" "$run_dir/fresh.counts"
```

To replay the census with the projected-prefix method, use the recorded pilot order. The comparison includes every count and omits the measured running time. [Uniform projected-prefix rows](logs/s7_prefix11_projected_replay.tsv)

```sh
python3 -IB s7_prefix11.py check --binary "$run_dir/prefix11" --projected-prefix \
    --pilot-order logs/s7_prefix11_pilot.tsv > "$run_dir/projected.tsv"
cut -f1-8,10- "$run_dir/projected.tsv" > "$run_dir/projected.counts"
cut -f1-8,10- logs/s7_prefix11_projected_replay.tsv > "$run_dir/committed.counts"
cmp "$run_dir/committed.counts" "$run_dir/projected.counts"
```

For the original table, select the traversal recorded on each type. The report joins the rows by type and graph6.

```sh
mkdir -p "$run_dir/by-mode"
for mode in plain memoized projected; do
    case "$mode" in
        plain) set -- ;;
        memoized) set -- --memoize ;;
        projected) set -- --projected-prefix ;;
    esac
    awk -F '\t' -v method="$mode" 'NR > 1 && $11 == method {print $1}' \
        logs/s7_prefix11_check.tsv > "$run_dir/types"
    xargs python3 -IB s7_prefix11.py check --binary "$run_dir/prefix11" "$@" \
        --pilot-order logs/s7_prefix11_pilot.tsv --types < "$run_dir/types" > "$run_dir/by-mode/$mode.tsv"
done
awk 'FNR == 1 && NR != 1 {next} {print}' "$run_dir"/by-mode/*.tsv > "$run_dir/check.tsv"
python3 -IB s7_prefix11.py report --results "$run_dir/check.tsv" > "$run_dir/table.md"
```

## Relation to Erdős #530

The Sidon-set literature motivating the rank inequality includes the strict upper coefficient of Phal–Gemini and the lower coefficient $1/(3\sqrt3)$ of Bailleul–Riblet. The October 2026 *sidon-palomar* report is the earliest proof of $2/(3\sqrt3)$ in the supplied collection. Park also proves that coefficient. The stopping-graph computation concerns the split-average criterion in the rank-facet reduction. The literature comparison uses the four supplied offline papers. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
