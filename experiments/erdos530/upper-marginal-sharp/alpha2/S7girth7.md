# The S7 split bound at odd girth seven

**[Proved on paper]** If a finite graph has exactly one odd cycle and its length is at least seven, S7 holds for every edge-first priority rule, on every support. The graph can have arbitrarily many vertices and even cycles. Consequently the rank facet $x(V)\le2$ holds on its complement for every randomized maximum-cardinality rule at arbitrary independent retentions.

**[Proved from exact computation]** Fix a support and its edge order in a graph of odd girth at least seven. Read edges until the **induced graph on their endpoints** first becomes non-bipartite. If this induced graph has at most ten vertices, S7 holds on the support for every choice of the remaining priorities. Sections 3–3c cover the cases containing a seven-cycle, including all 18 nine-vertex and all 112 ten-vertex stopping types. The result applies inside graphs of unbounded order. [Odd-girth-nine case](S7girth11.md)

## 1. A paper criterion using the first completed odd cycle

**[Cited: S7beyond.md §1, D.md §1]** Fix disjoint $I,D$ and restrict the graph and rule to $R=I\cup D$. For $S$ uniform on the subsets of $D$, put $X=I\cup S$, $Y=I\cup(D\setminus S)$. Each vertex of $I$ is shared and the others have independent fair assignments. The winner $f(Z)$ is the first edge contained in $Z$, then the first singleton, with $f(\varnothing)=\varnothing$. Write $P(Z)=\{v:v\in f(Z\cup\{v\})\}$ and $K=P(X)\cap P(Y)$ in the restricted graph. S7 asks for $\mathbb E|K|\le2$. If every possible winner in each copy meets a set $L$ at most once, the split swap gives $\mathbb E|K\cap L|\le1$. The same statement holds with the assignments outside $L$ fixed, provided the winner condition holds throughout that family. In particular two independent colour classes suffice on a bipartite support. [Locality and the bipartite case](S7beyond.md) · [Conditioned swap](D.md)

**[Proved]** On a non-bipartite support, let $e$ be the first edge for which the **listed edges** through $e$ contain an odd cycle. Let $F$ be the preceding edges and $U$ their endpoints. Both ends of $e$ already belong to $U$. Let $C$ be a shortest odd cycle of $(U,F\cup\{e\})$, of length $2k+1$. The paper criterion is

$$
k\ge3,\qquad H[U]-e\text{ is bipartite}. \tag{1}
$$

Under (1), S7 holds even after fixing the assignments outside $U$. This implies the first result above. In a graph with a unique odd cycle, every induced support is bipartite or contains that same cycle, and deleting the edge that completed it destroys every odd cycle on $U$.

**[Proved]** At least one copy contains an edge of $F\cup\{e\}$, since two independent sets cannot cover its odd cycle. Its winner after any one vertex is forced still belongs to this prefix. Thus $K\subseteq U$, as in the prefix localization of S7beyond.md §1. Fix the exterior assignments. Colour $H[U]-e$ with classes $A,B$, putting the two ends of $e$ in $A$. This is possible because $C-e$ joins them by an even path. Write the path as $a_0,b_1,a_1,\ldots,b_k,a_k$ with $b_i\in B$. Every edge of $F$ crosses these classes. Every vertex of $U$ is incident with an edge of $F$. In the whole graph each edge meets $B$ at most once, and the only edge meeting $A$ twice is $e$. Accordingly $\mathbb E|K\cap B|\le1$ by the conditioned swap.

## 2. Counting the pivots in $A$

**[Proved, extending D.md §2]** Fix the $B$ assignments as well and write $B_X=B\cap X$, $B_Y=B\cap Y$. Orient the copies so that $B_X$ meets $\{b_1,b_k\}$. When the two ends of $e$ are both present in $X$, an earlier edge of the path is present there. Thus $e$ can never win in this copy, including after forcing an $A$-vertex. Make a list $L$ by omitting $e$ and scanning the remaining edges and singletons. Skip structures with an absent vertex outside $A$. Stop at the first remaining structure disjoint from $A$. For each intervening structure record its unique $A$-vertex the first time it occurs. The winner's $A$-vertex, if any, is the first present member of $L$. This construction allows edges to exterior vertices and a winning edge lying wholly outside $A$. [List argument on the cycle](D.md)

**[Proved]** Put $E=N_F(B_Y)\subseteq A$, $m=|E|$. Let $T$ be the initial segment of $L$ before its first member of $E$, or all of $L$ if there is none. Put $t=|T|$. Conditional on the fixed assignments,

$$
\mathbb E|K\cap A|\ \le\ 2^{-t}+2^{1-m}(1-2^{-t}). \tag{2}
$$

* **[Proved]** An $E$-pivot requires every member of $T$ absent from $X$. This has probability at most $2^{-t}$. Freeze the assignments outside $E$ satisfying that condition. The first copy's winner meets $E$ at most once. Whenever the second copy contains any member of $E$, it contains an $F$-edge, so its winner also meets $E$ at most once. If it contains none, its winner misses $E$. The conditioned swap bounds the contribution from $E$ by $2^{-t}$.
* **[Proved]** If $Y$ contains an $E$-vertex, forcing any $v\in A\setminus E$ there still gives an $F$-winner whose $A$-endpoint belongs to $E$. Thus a common pivot in $A\setminus E$ requires all of $E$ absent from $Y$ and hence present in $X$. Such a pivot must lie in $T$. Its $j$-th member requires its $j-1$ predecessors absent from $X$. These and the $m$ required absences from $Y$ concern distinct vertices. Their joint probability is $2^{-(m+j-1)}$, or zero if any required absence concerns a shared vertex. Summing over $1\le j\le t$ gives the second term of (2).

**[Proved]** If $B_Y$ is nonempty, then $m\ge1$, since all $B$-vertices meet $F$. Formula (2) is at most one for $m\ge1$, including when a vertex off the cycle has just one earlier neighbour. For $m\ge2$ and $t\ge1$ it is at most $3/4$. If $I$ meets $B$, both copies always meet $B$ and this finishes the $A$ bound.

**[Proved, extending D.md §3]** Suppose $I\cap B=\varnothing$. All $2^{|B|}$ assignments of $B$ have equal weight at the fixed exterior. For $B_X=B$ and $B_Y=\varnothing$, every vertex of $A$ occurs in $L$ by its incident $F$-edge. Write $u$ for the $A$-endpoint of the very first edge, so $L$ begins with $u$. Let $v$ be the later of $a_0,a_k$ in $L$. The set $A\setminus\{v\}$ is independent. Its contribution is at most one, also with the assignment of $v$ fixed. A first-copy pivot at $v$ requires every predecessor absent. There is at least one predecessor if $u$ is an end of $e$, and at least two otherwise, namely $u$ and the earlier end. Thus the excess over one on this assignment is at most $1/2$ or $1/4$, respectively.

**[Proved]** For each $b\in B\cap C$ for which $ub\notin F$, put only $b$ in $B_Y$ and put the rest in $B_X$. The latter still meets $\{b_1,b_k\}$ and contains the $B$-endpoint of the first edge. The list still begins with $u$. Now $E$ contains both path neighbours of $b$ and omits $u$, so $m\ge2$ and $t\ge1$. This assignment supplies a deficit of at least $1/4$.

**[Proved, using S7beyond.md §3]** There are enough distinct choices of $b$. The shortest odd cycle $C$ is isometric in the graph of **listed** edges through $e$. Indeed a shorter path between two cycle vertices, joined to each cycle arc, would give two closed walks shorter than $C$, one of them odd. If $u$ is an end of $e$, chordlessness gives just one $F$-neighbour of $u$ in $B\cap C$. Otherwise any two of its $F$-neighbours on $C$ are at cycle distance at most two, by the path through $u$ and isometry. On a cycle of length greater than six such a set fits in an arc of length two. To see this, label positions within two of one member by $-2,\ldots,2$. If the extremes differed by more than two, the other way around would also be longer than two. An arc of length two contains at most two of the independent $B$-vertices. This applies even when $u$ is off $C$. Thus there are at least $k-1\ge2$ choices in the endpoint case and $k-2\ge1$ otherwise. [Shortest-cycle distance lemma](S7beyond.md)

**[Proved]** The singleton assignments cover the corresponding excess on the empty-side assignment. Reversing the roles of the copies covers the other empty side. Since $|B|\ge k\ge3$, the two sets of singleton assignments are disjoint. Every remaining assignment satisfies (2) with $m\ge1$. Averaging gives $\mathbb E|K\cap A|\le1$ at each fixed exterior. Together with the bound for $B$ and $K\subseteq U$ this proves (1). The length assumption enters in the arc bound, the number of available singleton assignments and their disjointness.

**[Cited: S7graphs.md, “Rank inequality at arbitrary retentions”]** Where S7 holds for every pattern and every priority rule, the two-copy reduction gives $\sum_v(2-\pi_v)p_v^2/\pi_v\le2$ on the complement. Here $\pi_v>0$ is the independent retention probability and $p_v$ is the selection marginal. Convexity covers every randomized maximum-cardinality rule, and vertices of zero retention may be deleted. This gives the stated facet for graphs with a unique odd cycle of length at least seven. [Rank reduction](S7graphs.md#rank-inequality-at-arbitrary-retentions-proved)

## 3. The first non-bipartite induced support on seven or eight vertices

**[Proved]** Use the stopping rule of S7beyond.md §1 for this result. Let $F'$ be the prefix **including** the edge which first makes the induced graph on the endpoints non-bipartite. Denote that graph by $J=H[W]$ and the endpoint set immediately before this step by $W_0$. The listed edges $F'$ can still form a bipartite graph. If $I$ meets $W_0$, some edge of the earlier prefix lies in at least one copy in every split, so $K\subseteq W_0$. The two independent classes of $H[W_0]$ prove S7. It remains to test $i=I\cap W\subseteq W\setminus W_0$. The stopping edge added at most two vertices. [Bipartite prefix argument](S7beyond.md)

**[Proved]** Freeze every assignment outside $W$. Write $x,y$ for the parts of the copies inside $W$. A copy is active when it contains an edge of $F'$. Let $w(x)$ be its first such edge, with value $\varnothing$ when inactive, and put $P_0(x)=\{v\in W:v\in w(x\cup\{v\})\}$. An active copy has exactly these pivots and none outside $W$. The following bounds hold on each split.

| Active copies | Upper bound for $\lvert K\rvert$ |
| --- | --- |
| Both | $\lvert P_0(x)\cap P_0(y)\rvert$, exactly |
| Neither | $4$, since every common pivot belongs to one of the two winners |
| Only $x$ | $\lvert w(x)\setminus y\rvert+\mathbf1_{Q\ne\varnothing}+\mathbf1_{J[Q]\text{ contains an edge}}$, where $Q=P_0(x)\cap y$ |

**[Proved]** In the last row a pivot outside $y$ is already in $x$ and must be in $w(x)$. The pivots in $Q$ must belong to the other copy's winner. That winner meets $Q$ twice only along an edge of $J[Q]$. Exchanging $x,y$ gives the remaining orientation. When $i=\varnothing$, the number of splits with neither copy active is the number of proper two-colourings of $(W,F')$, equal to $2^c$ for $c$ components if bipartite and zero otherwise. When $i\ne\varnothing$ it is zero, since every vertex of $W$ meets $F'$.

**[Proved]** A sharper bound keeps the *same* priority list on the inactive side across its mixed splits. For the orientation in which $x$ alone is active, each $v\in P_0(x)$ requests a pivot in the other copy on the input $T=y\cup\{v\}$. If $w(T)\ne\varnothing$ its contribution is exactly $\mathbf1_{v\in w(T)}$. For the remaining requests write $h(T,v)$ for their multiplicities.

**[Proved]** For a fixed exterior of this copy, discard structures requiring an absent exterior vertex and project the others onto $W$. Discard later occurrences of the same projection. After $F'$ the projections are internal edges of $J$ outside $F'$, singletons of $W$, and possibly $\varnothing$. Deleting the empty projection can only increase the total reward, since its contribution to every request is zero. Appending any missing singleton or edge also gives an upper bound. Thus it suffices to maximize over permutations of the remaining internal edges and the singletons. Let $\mathcal L$ be this candidate set and $\mathcal L_T=\{c\in\mathcal L:c\subseteq T\}$. If $M\subseteq\mathcal L$ has already been read, the largest remaining reward obeys

$$
V(M)=\max_{c\in\mathcal L\setminus M}
  \left(\sum_{\substack{T:\,M\cap \mathcal L_T=\varnothing\\c\subseteq T}}
          \ \sum_{v\in c}h(T,v)+V(M\cup\{c\})\right),
\qquad V(\mathcal L)=0 .
$$

**[Proved]** Each newly resolved input earns precisely the indicated amount on its first eligible structure. Ineligible next choices may be postponed until all requests have been resolved. Reversing the interior split gives the same requests for the other mixed orientation. The two fixed exteriors may induce different lists, but $V(\varnothing)$ bounds each of them. Adding the two mixed bounds to the first two rows of the table bounds the full split sum for every exterior and every continuation of the prefix.

**[Proved]** For odd girth at least seven and $|W|\le8$, the induced $J$ contains a chordless $C_7$. If there is an eighth vertex it has a neighbour because it is a prefix endpoint. Adjacent neighbours on the cycle would make a triangle, and neighbours at cycle distance three would make a five-cycle. Its neighbours must therefore be pairwise at cycle distance two. The arc bound in §2 allows at most two. Up to isomorphism $J$ is $C_7$, $C_7$ with a leaf, or $C_7$ with an extra common neighbour of vertices at distance two.

**[Exact computation]** For each of these three graphs the checker starts with an empty list and appends each unused edge up to automorphisms fixing the ordered prefix. It stops at the first non-bipartite induced endpoint set and records the prefix if that set is all of $J$. For every $i\subseteq W\setminus W_0$ it exhausts the splits. It uses the table first and the recurrence whenever the table alone exceeds $2\cdot2^{|W\setminus i|}$. All pairs satisfy the bound. An independent loop over every labelled edge permutation checks the orbit totals.

| $J$ | Labelled edge orders reaching $J$ first | Prefix orbits | Prefix/intersection pairs | Pairs requiring the recurrence |
| --- | ---: | ---: | ---: | ---: |
| $C_7$ | 5,040 | 216 | 468 | 21 |
| $C_7$ with a leaf | 25,872 | 7,560 | 16,224 | 231 |
| $C_7$ with an extra common neighbour | 245,952 | 23,484 | 49,680 | 1,088 |

**[Proved from exact computation]** For each of these three stopping graphs the enumeration exhausts the prefixes and the proof allows arbitrary remaining vertices, edges, vertex priorities and exterior assignments. This proves the result for $|W|\le8$ in graphs of every order. [Recurrence and exhaustive check](s7_prefix_extension.py) · [Reproduction log](logs/s7_girth7.log)

## 3b. Nine-vertex stopping graphs containing a seven-cycle

**[Proved]** A nine-vertex graph $J$ of odd girth seven occurs at the stop in §3 precisely when there is an edge $e$ and a nonempty subset $A$ of its endpoints such that $J[W_0]$ is bipartite and has no isolated vertex, where $W_0=V(J)\setminus A$. Indeed, every vertex seen before $e$ lies on an earlier edge. Conversely, list all edges of $J[W_0]$ and then $e$. Every earlier endpoint set induces a bipartite graph, and $e$ brings the endpoint set to all of $J$.

**[Exact computation]** There are **18 isomorphism types**. The first count filters the 22 nine-vertex graphs in the odd-girth-at-least-seven census by shortest odd cycle and existence of a stopping prefix. An independent count starts with a fixed $C_7$ on $0,\ldots,6$. Any chord would make a triangle or a five-cycle. The two remaining vertices $a,b$ have $2^{15}$ possible attachments, including the choice of the edge $ab$. The checker tries them all, excludes shorter odd cycles, and applies the preceding endpoint criterion. To identify the unmarked graph, it minimizes the two neighbourhood masks and the $ab$ indicator over every seven-cycle, both orientations, all starts and both orders of $a,b$. The resulting triples agree in the two counts. For each triple the number of markings attaining it also agrees with the separately enumerated automorphism group order. The disconnected type is $C_7\sqcup K_2$. [Graph census](logs/s7_prefix9_census.log) · [Nine-vertex graph generator](s7_graphs.py)

**[Proved]** There is an independent count of the work in the prefix search. On a fixed labelled $J$ with $m$ edges, choose a set $F$ of earlier edges and the stopping edge $e$. Keep the choice if the endpoints of $F$ induce a bipartite graph and adjoining $e$ covers $V(J)$. Write $k=|F|$ and let $s$ count the automorphisms fixing each edge in $F\cup\{e\}$ as an unordered pair. All $k!$ orders of $F$ are valid, and each prefix has $|\mathrm{Aut}(J)|/s$ labelled images. This choice therefore contributes

$$
k!(m-k-1)!\quad\text{to the labelled full-order count},\qquad
\frac{k!s}{|\mathrm{Aut}(J)|}\quad\text{to the prefix-orbit count}.
$$

For the number of prefix/intersection tests, multiply the second contribution by $2^{|A|}$. The search tests every $i\subseteq A$ on each prefix representative. Intersections meeting $W_0$ are covered by §3. The same formula gives a uniform pilot sample of prefix orbits by choosing $(F,e)$ with weight $k!s$ and uniformly ordering $F$.

**[Proved]** The checker evaluates the table in §3 with one bit per assignment $x\supseteq i$. Let bit $x$ of $B_v$ indicate that $v$ lies on the first listed edge contained in $x$. Its bit can be set only when $v\in x$, so $B_v$ together with its shift right by $2^v$ gives exactly the assignments with $v\in P_0(x)$. A second table uses the reversed index $V(J)\setminus x$. On the valid assignments, subtracting the numerical mask $i$ from $x$ removes those shared vertices without a borrow. Shifting the reversed table left by $i$ thus reads the other copy $y$. Intersecting bitsets gives the both-active pivot sum. In the mixed row, a union over vertices detects a nonempty $Q$, and a union over edges detects an edge inside $Q$. Counting set bits gives the integer numerator of the same table.

**[Proved]** When that numerator exceeds $2\cdot2^{9-|i|}$, the checker solves the projected-tail recurrence of §3. For each request input $T$, let $m_T$ be its maximum reward over eligible candidates. Reading $c$ next resolves all outstanding inputs containing $c$ and loses $m_T-r(T,c)$ on each of them, where $r(T,c)$ is its reward. The maximum reward over lists equals $\sum_T m_T$ minus the minimum total loss. The set of outstanding inputs determines all future choices, since every previously read candidate covers none of them. A candidate attaining the maximum on every outstanding input it covers can move to the front of an optimal list. Otherwise the recursion tries each candidate that resolves an input. This gives a second implementation to compare with the original recurrence indexed by used candidates. [Prefix search and recurrences](s7_prefix_extension.py) · [Packed split table](s7_prefix9.py)

**[Exact computation]** All **31,775,104** prefix/intersection pairs satisfy the bound $2\cdot2^{9-|i|}$, including all **140,682** pairs that needed the recurrence. Each row uses one labelled graph. The neighbourhoods in the table refer to the marked cycle $C$, and the type number can be passed to the checker. The two counts of labelled orders, prefix orbits and intersection tests agree in every row. The last column gives the CPU time spent on the exhaustive search for that graph. [Full enumeration](logs/s7_prefix9_all.log)

| Type | $N_C(a)$ | $N_C(b)$ | Edge $ab$ | Labelled orders | Prefix orbits | Pairs | Refined | CPU s |
| ---: | --- | --- | :---: | ---: | ---: | ---: | ---: | ---: |
| 1 | $\varnothing$ | $\varnothing$ | yes | 25,872 | 1,188 | 2,544 | 0 | 0.03 |
| 2 | $\{0\}$ | $\{0\}$ | no | 152,928 | 24,318 | 51,192 | 387 | 0.95 |
| 3 | $\{0\}$ | $\{1\}$ | no | 152,928 | 42,696 | 92,160 | 463 | 1.44 |
| 4 | $\{0\}$ | $\{3\}$ | no | 152,928 | 43,596 | 92,928 | 16 | 1.05 |
| 5 | $\{0\}$ | $\{2\}$ | no | 152,928 | 43,776 | 92,976 | 420 | 1.40 |
| 6 | $\varnothing$ | $\{0\}$ | yes | 228,672 | 57,504 | 121,296 | 14 | 1.33 |
| 7 | $\{0\}$ | $\{3\}$ | yes | 1,768,320 | 148,188 | 310,440 | 28 | 3.53 |
| 8 | $\{0\}$ | $\{1,3\}$ | no | 1,516,320 | 274,608 | 585,000 | 2,020 | 8.50 |
| 9 | $\{0\}$ | $\{2,4\}$ | no | 1,516,320 | 283,368 | 593,736 | 1,040 | 7.75 |
| 10 | $\{0\}$ | $\{0,2\}$ | no | 1,516,320 | 329,568 | 691,032 | 7,494 | 14.97 |
| 11 | $\varnothing$ | $\{0,2\}$ | yes | 1,830,240 | 347,508 | 727,776 | 3,472 | 11.72 |
| 12 | $\{0,2\}$ | $\{3,5\}$ | no | 15,194,880 | 353,712 | 732,900 | 1,576 | 9.89 |
| 13 | $\{0\}$ | $\{1\}$ | yes | 2,698,560 | 470,148 | 986,544 | 1,275 | 12.26 |
| 14 | $\{0,2\}$ | $\{2,4\}$ | no | 15,194,880 | 488,742 | 1,017,348 | 7,592 | 18.67 |
| 15 | $\{0,2\}$ | $\{0,2\}$ | no | 21,375,360 | 554,556 | 1,154,224 | 14,837 | 26.84 |
| 16 | $\{0\}$ | $\{1,6\}$ | yes | 28,512,000 | 1,812,306 | 3,771,288 | 13,693 | 57.79 |
| 17 | $\{0\}$ | $\{1,3\}$ | yes | 22,331,520 | 2,792,364 | 5,811,216 | 19,903 | 142.91 |
| 18 | $\{0,2\}$ | $\{1,3\}$ | yes | 319,196,160 | 7,226,994 | 14,940,504 | 66,452 | 348.18 |
| **Total** | | | | **433,517,136** | **15,295,140** | **31,775,104** | **140,682** | **669.2** |

**[Proved from exact computation]** In a support of any size and odd girth at least seven, suppose the first non-bipartite induced endpoint graph has nine vertices and contains a seven-cycle. Section 3 and the table above bound the conditional expected number of common pivots by two for every fixed exterior assignment and every continuation of the order. The earlier finite-graph census gives the rank result for complements of graphs on at most nine vertices with odd girth at least seven. [Earlier finite-graph result](S7graphs.md)

**[Computation]** The first pilot sampled 200 prefix orbits per graph with replacement and projected 6.83 CPU-hours for the scalar calculation. The packed pilot used 500 per graph and projected 0.27 CPU-hours. Both estimates include drawing the prefixes. The scalar checker also exhausted the three smallest types, with 0, 387 and 463 pairs requiring the recurrence. [Scalar pilot](logs/s7_prefix9_pilot.log) · [Packed pilot](logs/s7_prefix9_packed_pilot.log) · [Three scalar enumerations](logs/s7_prefix9_scalar.log)

**[Computation]** The packed and scalar tables agreed on all 37,882 intersection numerators for 18,000 sampled prefixes. Both recurrences gave identical optima on all 173 refined pairs. They also agreed with direct permutation on 32 six-candidate reward tables. For the $C_5$ prefix $01,12,23,04$ and $i=\varnothing$, the refined bound is $70/32$. Appending $34$ and listing singletons in numerical order gives the direct split sum $68/32=17/8>2$. With vertex $4$ shared, both the bound and the direct sum are $34/16$. The default seven- and eight-vertex check reproduced the §3 rows and the rest of its recorded output byte for byte. [Controls](logs/s7_prefix9_controls.log) · [Default regression output](logs/s7_girth7.log)

Run the following commands in this directory to replay the classification, controls, pilots and exhaustive check. The benchmark logs use process CPU time. The final line gives the command for the earlier default regression.

~~~sh
python3 -IB s7_prefix9.py census
python3 -IB s7_prefix9.py controls --samples 1000
python3 -IB s7_prefix9.py pilot --scalar
python3 -IB s7_prefix9.py check --scalar --types 1 2 3
python3 -IB s7_prefix9.py pilot --samples 500
python3 -IB s7_prefix9.py check
/usr/bin/time -f 'exit_code=%x' python3 -IB s7_girth7.py
~~~

## 3c. Ten-vertex stopping graphs containing a seven-cycle

**[Exact computation]** All **112** stopping types pass. The test covers **26,420,311,140** prefix orbits and **54,228,121,140** prefix/intersection pairs. The coarse table in §3 proves the bound for all but **49,319,556** pairs. For each of these the exact projected-tail recurrence gives a numerator at most $2\cdot 2^{10-|i|}$. [Exhaustive results](logs/s7_prefix10_all.log)

**[Proved from exact computation]** Fix the exterior assignments and any continuation of the edge and vertex priorities. If the first non-bipartite induced endpoint graph $J$ has ten vertices and contains a seven-cycle in a graph of odd girth at least seven, the conditional split average of $|K|$ is at most two. Section 3 handles intersections meeting the preceding endpoint set $W_0$. For every other intersection the computation tests its restriction $i\subseteq V(J)\setminus W_0$. This proves S7 for these patterns inside graphs of arbitrary order.

**[Exact computation]** Of the 136 ten-vertex non-bipartite graphs in the odd-girth-at-least-seven census, 133 have a seven-cycle. Counting the earlier edge sets and stopping edges by the formula in §3b gives a positive number of prefixes for 112 graphs. A second enumeration fixes a labelled chordless $C_7$. Each of the three outside vertices may have any cycle neighbourhood whose members avoid distances one and three. There are 15 choices per vertex and eight choices for the edges among them. The checker covers all $15^3\cdot8=27{,}000$ labelled attachments, discards shorter odd cycles and applies the bipartite, isolate-free endpoint criterion of §3b. Both enumerations give the same 112 type keys and the same automorphism order for each. [Census and graph6 identifiers](logs/s7_prefix10_census.log) · [Two enumerations](s7_prefix10.py)

**[Proved]** The type key $(a,b,c,t)$ is minimized over every seven-cycle, its 14 rooted orientations and the six orders of the other vertices. The first three entries are the cycle-neighbourhood bitmasks of the ordered outside vertices $A,B,C$. Bits 0, 1 and 2 of $t$ record the edges $AB,AC,BC$ in that order. If $J$ has $c_7$ seven-cycles and gives $d$ distinct labelled attachments to the fixed cycle, then $|\mathrm{Aut}(J)|=84c_7/d$. Indeed, the $84c_7$ labellings giving a marked cycle fall into equal fibres of size $|\mathrm{Aut}(J)|$ over these attachments.

**[Computation]** The packed checker of §3b sampled 500 uniform prefix orbits with replacement per type, using seed $5{,}301{,}000+j$ for type $j$. All 116,522 intersection numerators in the pilot passed after 98 refinements. Scaling each type's process time by its orbit count projected **282.495 CPU-hours** for the direct enumeration. The type-by-type projections determined the order of the exhaustive search. [Packed pilot](logs/s7_prefix10_pilot.log)

**[Proved]** Let $F$ be a proper prefix, $U$ its endpoints and $T_F(i)$ the sum of the three-row table of §3 on all ten vertices. Every $i\subseteq V(J)\setminus W_0$ at a descendant stop is disjoint from $U$. Every active winner and all of its pivots lie in $U$, so each table entry depends only on the complementary assignments on $U$. Each such assignment occurs $2^{10-|U|-|i|}$ times. Hence $T_F(i)=T_F(\varnothing)/2^{|i|}$.

**[Proved]** A table entry can only decrease when an edge is appended. The winner and pivots of an active copy are fixed. If neither copy was active, its old allowance of four bounds every new row. In particular, a common pivot of two active copies belongs to at least one of their winning edges because the copies cover the vertex set. If only $x$ was active and $y$ becomes active, common pivots outside $y$ belong to $w(x)\setminus y$. Those in $Q=P_0(x)\cap y$ belong to the new winner of $y$, which meets $Q$ twice only if $J[Q]$ contains an edge. This is precisely the old mixed-row bound. Thus $T_F(\varnothing)\le 2\cdot2^{10}$ certifies every continuation under that node by the coarse table alone.

**[Exact computation]** The incremental checker visits canonical next edges under the automorphisms fixing each earlier edge. At a node passing the preceding test it adds the counts of all its completions. These counts depend only on the used edge set, which determines the endpoint set and the stabilizer. At a stopping edge it counts one prefix, $2^{|V(J)\setminus W_0|}$ intersections and the orbit size times the factorial of the number of unlisted edges in labelled full orders. The resulting three totals agree with the independent §3b formula on each of the 112 graphs. The complete search visited 686,784,266 tree branches in 855.242 CPU-seconds.

For a copy $x$ newly activated by edge $e$, its pivots are the endpoints of $e$ together with each vertex outside $x$ joined to $x$ by an earlier edge. The checker updates only the splits with a newly active copy, counting both orientations once each. For every terminal numerator over the threshold it also recomputes the full coarse sum from the winner tables, then solves the minimum-loss recurrence of §3b. The **refined** column thus counts exactly the terminal pairs whose own coarse numerator exceeds the threshold. The CPU column measures the incremental enumeration for each graph, including construction of its tree of edge sets. [Incremental checker](s7_prefix10.cpp) · [All 112 results](logs/s7_prefix10_all.log)

<details>
<summary>Counts and CPU time for each ten-vertex stopping type</summary>

| Type | $(a,b,c,t)$ | Automorphisms | Labelled orders | Prefix orbits | Pairs | Refined | CPU s |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | (0, 0, 0, 3) | 28 | 161,280 | 3,900 | 8,280 | 0 | 0.001 |
| 2 | (0, 0, 1, 1) | 4 | 157,104 | 49,188 | 104,592 | 0 | 0.008 |
| 3 | (1, 1, 1, 0) | 12 | 1,101,600 | 61,410 | 128,520 | 744 | 0.025 |
| 4 | (0, 0, 5, 1) | 8 | 1,579,680 | 170,148 | 357,192 | 0 | 0.014 |
| 5 | (0, 0, 1, 6) | 4 | 1,560,960 | 213,360 | 447,180 | 0 | 0.015 |
| 6 | (1, 2, 4, 0) | 2 | 1,003,680 | 268,080 | 584,160 | 1,126 | 0.044 |
| 7 | (1, 2, 16, 0) | 2 | 1,008,000 | 274,560 | 590,400 | 30 | 0.025 |
| 8 | (1, 4, 16, 0) | 2 | 1,020,960 | 283,620 | 597,840 | 0 | 0.025 |
| 9 | (1, 1, 2, 0) | 2 | 1,029,600 | 316,620 | 669,600 | 1,677 | 0.060 |
| 10 | (1, 1, 8, 0) | 2 | 1,044,000 | 323,580 | 677,520 | 38 | 0.032 |
| 11 | (1, 1, 4, 0) | 2 | 1,049,760 | 324,780 | 678,240 | 1,896 | 0.066 |
| 12 | (0, 1, 1, 1) | 2 | 1,545,120 | 417,648 | 875,712 | 64 | 0.033 |
| 13 | (0, 0, 1, 3) | 2 | 2,004,480 | 475,908 | 998,952 | 0 | 0.019 |
| 14 | (1, 2, 8, 0) | 1 | 1,010,880 | 551,880 | 1,181,760 | 36 | 0.048 |
| 15 | (0, 1, 2, 1) | 1 | 1,509,120 | 739,896 | 1,564,944 | 60 | 0.048 |
| 16 | (0, 1, 8, 1) | 1 | 1,516,320 | 752,976 | 1,579,104 | 0 | 0.036 |
| 17 | (0, 1, 4, 1) | 1 | 1,519,200 | 755,256 | 1,580,304 | 0 | 0.041 |
| 18 | (1, 8, 80, 0) | 4 | 10,105,920 | 841,860 | 1,821,480 | 60 | 0.040 |
| 19 | (1, 2, 40, 0) | 4 | 10,200,960 | 879,420 | 1,861,200 | 12 | 0.035 |
| 20 | (1, 4, 16, 2) | 4 | 11,819,520 | 941,418 | 1,945,872 | 0 | 0.023 |
| 21 | (0, 1, 8, 3) | 4 | 12,723,840 | 950,736 | 1,975,464 | 0 | 0.016 |
| 22 | (1, 1, 10, 0) | 4 | 10,549,440 | 1,113,120 | 2,316,480 | 2,749 | 0.095 |
| 23 | (1, 1, 20, 0) | 4 | 10,771,200 | 1,149,780 | 2,360,760 | 1,538 | 0.066 |
| 24 | (1, 8, 80, 1) | 8 | 104,198,400 | 1,201,248 | 2,575,332 | 60 | 0.031 |
| 25 | (1, 10, 80, 0) | 8 | 94,435,200 | 1,207,860 | 2,806,800 | 966 | 0.058 |
| 26 | (1, 4, 5, 0) | 4 | 11,018,880 | 1,334,100 | 2,778,960 | 18,201 | 0.379 |
| 27 | (1, 1, 5, 0) | 4 | 11,404,800 | 1,373,640 | 2,860,800 | 20,448 | 0.434 |
| 28 | (0, 0, 5, 6) | 4 | 13,464,000 | 1,440,480 | 3,000,600 | 9,242 | 0.199 |
| 29 | (0, 1, 66, 2) | 4 | 15,174,720 | 1,464,798 | 3,043,512 | 572 | 0.090 |
| 30 | (1, 2, 20, 0) | 2 | 10,090,080 | 1,676,760 | 3,642,240 | 2,341 | 0.103 |
| 31 | (1, 4, 40, 0) | 2 | 10,274,400 | 1,767,480 | 3,724,800 | 36 | 0.066 |
| 32 | (1, 2, 16, 2) | 2 | 11,577,600 | 1,792,176 | 3,801,384 | 60 | 0.046 |
| 33 | (1, 2, 10, 0) | 2 | 10,406,880 | 2,170,680 | 4,593,840 | 7,208 | 0.232 |
| 34 | (1, 5, 8, 0) | 2 | 10,533,600 | 2,181,360 | 4,609,200 | 106 | 0.126 |
| 35 | (1, 5, 16, 0) | 2 | 10,644,480 | 2,250,960 | 4,683,120 | 448 | 0.116 |
| 36 | (1, 4, 20, 0) | 2 | 10,702,080 | 2,252,640 | 4,684,800 | 6,220 | 0.195 |
| 37 | (1, 1, 8, 2) | 2 | 12,147,840 | 2,334,636 | 4,857,744 | 128 | 0.068 |
| 38 | (0, 1, 1, 3) | 4 | 26,542,080 | 2,405,208 | 5,020,512 | 64 | 0.052 |
| 39 | (0, 1, 10, 1) | 2 | 16,466,400 | 2,606,076 | 5,426,424 | 60 | 0.071 |
| 40 | (0, 1, 20, 1) | 2 | 16,577,280 | 2,675,676 | 5,507,544 | 0 | 0.053 |
| 41 | (0, 1, 5, 1) | 2 | 16,894,080 | 3,091,236 | 6,443,304 | 396 | 0.127 |
| 42 | (0, 0, 5, 3) | 2 | 18,856,800 | 3,221,256 | 6,715,584 | 164 | 0.106 |
| 43 | (1, 2, 16, 1) | 2 | 19,054,080 | 3,314,328 | 6,921,552 | 82 | 0.064 |
| 44 | (5, 20, 33, 0) | 16 | 789,765,120 | 3,402,060 | 7,295,100 | 11,443 | 0.323 |
| 45 | (0, 1, 4, 3) | 2 | 21,242,880 | 3,479,736 | 7,268,544 | 0 | 0.052 |
| 46 | (1, 5, 33, 0) | 8 | 114,635,520 | 4,414,110 | 9,137,040 | 49,410 | 0.908 |
| 47 | (0, 1, 10, 2) | 1 | 12,669,120 | 4,615,296 | 9,730,704 | 7,899 | 0.321 |
| 48 | (0, 1, 20, 2) | 1 | 12,751,200 | 4,754,256 | 9,879,504 | 494 | 0.167 |
| 49 | (0, 1, 8, 5) | 1 | 13,979,520 | 4,923,432 | 10,244,928 | 96 | 0.115 |
| 50 | (1, 10, 40, 0) | 4 | 101,779,200 | 5,533,140 | 11,680,080 | 430 | 0.169 |
| 51 | (0, 1, 5, 2) | 1 | 13,004,640 | 5,583,696 | 11,633,904 | 26,215 | 0.664 |
| 52 | (1, 5, 16, 2) | 4 | 113,944,320 | 5,743,116 | 11,732,544 | 396 | 0.092 |
| 53 | (1, 5, 80, 0) | 4 | 101,969,280 | 5,757,000 | 11,847,840 | 10,507 | 0.283 |
| 54 | (1, 5, 40, 0) | 4 | 104,181,120 | 5,811,600 | 11,928,000 | 2,473 | 0.162 |
| 55 | (1, 2, 4, 1) | 1 | 19,019,520 | 6,498,336 | 13,695,264 | 4,955 | 0.254 |
| 56 | (1, 2, 8, 1) | 1 | 19,082,880 | 6,653,256 | 13,856,304 | 134 | 0.137 |
| 57 | (1, 1, 2, 2) | 1 | 19,212,480 | 7,543,896 | 15,746,064 | 12,419 | 0.428 |
| 58 | (0, 1, 2, 5) | 1 | 21,363,840 | 7,834,056 | 16,335,504 | 348 | 0.227 |
| 59 | (1, 10, 10, 0) | 6 | 157,455,360 | 7,976,040 | 16,747,200 | 15,476 | 0.561 |
| 60 | (1, 20, 20, 0) | 6 | 160,773,120 | 8,265,960 | 17,078,400 | 13,674 | 0.451 |
| 61 | (1, 5, 20, 0) | 4 | 109,313,280 | 8,434,500 | 17,434,320 | 42,911 | 0.911 |
| 62 | (1, 5, 5, 0) | 6 | 168,756,480 | 10,185,240 | 21,106,560 | 182,782 | 3.434 |
| 63 | (1, 2, 40, 1) | 4 | 225,452,160 | 11,484,948 | 23,382,192 | 45 | 0.083 |
| 64 | (0, 5, 40, 1) | 2 | 135,025,920 | 12,801,096 | 26,236,224 | 6,045 | 0.296 |
| 65 | (0, 5, 5, 1) | 4 | 196,940,160 | 15,505,248 | 32,134,272 | 67,969 | 1.468 |
| 66 | (5, 5, 5, 0) | 48 | 2,805,857,280 | 15,615,930 | 32,263,080 | 307,780 | 5.496 |
| 67 | (0, 1, 66, 5) | 4 | 245,410,560 | 16,722,198 | 34,657,632 | 1,052 | 0.477 |
| 68 | (0, 5, 20, 1) | 2 | 139,052,160 | 18,039,456 | 37,290,864 | 33,605 | 0.918 |
| 69 | (1, 4, 40, 4) | 2 | 161,049,600 | 19,537,716 | 40,175,904 | 1,438 | 0.307 |
| 70 | (5, 5, 40, 0) | 12 | 1,699,868,160 | 21,592,980 | 43,926,360 | 21,156 | 0.568 |
| 71 | (1, 2, 20, 1) | 2 | 224,346,240 | 22,098,816 | 45,788,544 | 4,029 | 0.274 |
| 72 | (1, 10, 80, 1) | 4 | 1,622,937,600 | 25,632,756 | 54,049,824 | 11,762 | 0.478 |
| 73 | (1, 4, 10, 4) | 2 | 211,593,600 | 26,386,596 | 55,252,824 | 25,720 | 0.944 |
| 74 | (1, 1, 8, 6) | 2 | 206,236,800 | 26,754,492 | 55,360,728 | 620 | 0.346 |
| 75 | (1, 8, 20, 4) | 2 | 212,181,120 | 27,144,996 | 56,097,144 | 1,706 | 0.414 |
| 76 | (1, 2, 10, 1) | 2 | 227,007,360 | 27,838,536 | 57,745,344 | 21,287 | 0.767 |
| 77 | (1, 2, 8, 3) | 2 | 229,582,080 | 27,950,232 | 57,900,048 | 482 | 0.279 |
| 78 | (1, 2, 5, 4) | 2 | 213,805,440 | 32,100,996 | 66,598,824 | 105,518 | 2.346 |
| 79 | (0, 1, 66, 6) | 2 | 228,839,040 | 33,152,736 | 68,686,704 | 90,594 | 2.289 |
| 80 | (5, 5, 20, 0) | 12 | 1,846,782,720 | 34,288,380 | 70,532,520 | 304,773 | 5.048 |
| 81 | (1, 2, 4, 5) | 2 | 291,496,320 | 36,218,676 | 75,241,344 | 4,117 | 0.559 |
| 82 | (1, 2, 20, 4) | 1 | 158,906,880 | 37,302,672 | 78,495,408 | 19,840 | 0.947 |
| 83 | (0, 1, 20, 3) | 1 | 172,419,840 | 39,287,280 | 81,221,280 | 822 | 0.384 |
| 84 | (1, 1, 2, 6) | 2 | 321,511,680 | 43,215,996 | 89,744,424 | 30,995 | 1.258 |
| 85 | (1, 1, 10, 2) | 1 | 163,745,280 | 48,995,592 | 101,503,008 | 106,617 | 2.718 |
| 86 | (0, 1, 10, 6) | 1 | 177,672,960 | 50,973,672 | 105,576,768 | 178,194 | 3.762 |
| 87 | (0, 1, 10, 5) | 1 | 195,488,640 | 51,573,408 | 106,704,672 | 14,314 | 1.436 |
| 88 | (1, 20, 40, 4) | 8 | 2,460,326,400 | 55,278,378 | 113,045,592 | 4,504 | 0.651 |
| 89 | (0, 1, 5, 3) | 1 | 265,870,080 | 69,929,448 | 145,113,552 | 84,349 | 2.332 |
| 90 | (5, 10, 80, 1) | 16 | 28,102,394,880 | 74,554,998 | 154,119,552 | 27,219 | 0.980 |
| 91 | (1, 20, 66, 2) | 4 | 2,553,258,240 | 77,414,436 | 157,477,824 | 17,185 | 0.753 |
| 92 | (1, 1, 66, 6) | 8 | 3,981,519,360 | 101,315,508 | 209,307,672 | 266,631 | 5.596 |
| 93 | (1, 10, 20, 4) | 4 | 2,440,108,800 | 105,832,956 | 220,942,224 | 52,065 | 2.092 |
| 94 | (1, 10, 66, 2) | 4 | 2,582,012,160 | 110,697,216 | 227,761,824 | 134,561 | 3.015 |
| 95 | (1, 8, 20, 5) | 4 | 2,578,763,520 | 110,710,332 | 227,745,828 | 2,758 | 0.930 |
| 96 | (1, 5, 80, 2) | 2 | 1,713,692,160 | 128,474,352 | 261,261,888 | 124,292 | 2.930 |
| 97 | (1, 5, 10, 4) | 4 | 2,483,239,680 | 139,950,576 | 288,699,984 | 355,174 | 7.945 |
| 98 | (0, 5, 5, 3) | 4 | 3,583,906,560 | 191,698,656 | 396,147,264 | 580,635 | 11.018 |
| 99 | (0, 5, 20, 3) | 2 | 2,441,836,800 | 219,819,408 | 452,319,792 | 336,540 | 6.550 |
| 100 | (1, 2, 20, 5) | 2 | 2,634,024,960 | 221,491,788 | 455,936,112 | 25,500 | 2.163 |
| 101 | (0, 5, 10, 5) | 2 | 2,728,252,800 | 290,970,852 | 599,486,208 | 765,948 | 16.905 |
| 102 | (1, 1, 10, 6) | 2 | 2,900,171,520 | 300,782,172 | 620,488,008 | 750,754 | 14.793 |
| 103 | (1, 5, 8, 6) | 2 | 3,107,324,160 | 303,486,588 | 625,421,232 | 207,856 | 6.308 |
| 104 | (5, 10, 33, 1) | 8 | 28,989,273,600 | 389,958,756 | 789,072,444 | 377,780 | 7.724 |
| 105 | (1, 2, 5, 5) | 2 | 3,994,289,280 | 397,012,452 | 820,493,808 | 428,499 | 11.585 |
| 106 | (1, 2, 10, 3) | 1 | 3,318,278,400 | 627,871,200 | 1,295,290,560 | 865,400 | 19.740 |
| 107 | (1, 66, 66, 3) | 12 | 59,475,306,240 | 786,969,618 | 1,621,930,152 | 1,551,039 | 32.397 |
| 108 | (1, 5, 66, 6) | 4 | 52,026,347,520 | 1,912,723,032 | 3,931,726,008 | 4,523,634 | 85.982 |
| 109 | (1, 10, 20, 5) | 2 | 40,685,137,920 | 2,689,090,020 | 5,511,198,240 | 2,922,118 | 57.733 |
| 110 | (1, 5, 10, 6) | 2 | 48,518,749,440 | 3,700,095,384 | 7,605,534,216 | 7,301,098 | 141.034 |
| 111 | (5, 10, 20, 5) | 16 | 692,868,556,800 | 4,406,883,726 | 9,002,154,624 | 7,164,145 | 120.071 |
| 112 | (5, 5, 10, 6) | 12 | 828,592,934,400 | 8,114,053,416 | 16,641,899,184 | 18,630,498 | 247.063 |
| **Total** | | | **1,839,950,140,464** | **26,420,311,140** | **54,228,121,140** | **49,319,556** | **855.242** |

</details>

**[Computation]** Direct enumeration with the original packed checker exhausted the 30 cheapest pilot types and reproduced every integer count, including 34,513 pairs requiring the recurrence. The packed and scalar implementations also agreed on 3,726 numerators from 1,792 sampled ten-vertex prefixes. The incremental and packed implementations agreed on 116,522 terminal numerators, all 98 corresponding exact refinements and 116,522 proper-prefix numerators. The incremental search reproduced all 18 accepted nine-vertex rows. Running the original nine-vertex checker on types 1–3 again reproduced 0, 387 and 463 refinements. On the five-cycle control the refined upper bound is $70/32$ and a direct split sum gives $68/32$. [Thirty direct enumerations](logs/s7_prefix10_unpruned.log) · [Scalar controls](logs/s7_prefix10_controls.log) · [Incremental comparisons and five-cycle control](logs/s7_prefix10_compare.log) · [Nine-vertex regression](logs/s7_prefix10_regression9.log)

Run these commands in this directory. The two workers process independent graphs in increasing order of their pilot projections.

~~~sh
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror s7_prefix10.cpp -o "$work/s7-prefix10"
python3 -IB s7_prefix10.py census
python3 -IB s7_prefix10.py pilot --samples 500
python3 -IB s7_prefix10.py controls --samples 16
python3 -IB s7_prefix10.py compare --samples 500 --binary "$work/s7-prefix10"
python3 -IB s7_prefix10.py check --jobs 2 --binary "$work/s7-prefix10" --pilot-order logs/s7_prefix10_pilot.log
python3 -IB s7_prefix10.py check --types 1 2 3 4 10 5 8 12 7 11 13 14 9 6 17 16 15 18 19 20 21 23 24 22 25 29 27 30 31 32
python3 -IB s7_prefix9.py check --types 1 2 3
~~~

## 4. Scope and checks

**[Cited: S7girth11.md §4]** For a given pattern, the odd-girth-nine proof applies whenever the first non-bipartite induced endpoint graph $J$ has odd girth at least nine, even if the full graph has a seven-cycle. Together with §§3–3c, this leaves only patterns in which $J$ contains a seven-cycle and has at least eleven vertices. The paper criterion (1) covers some of these as well. [Odd-girth-nine proof](S7girth11.md)

**[Proved]** The two stopping rules can both leave a case open. Join two vertex-disjoint seven-cycles $0,\ldots,6$ and $7,\ldots,13$ by the edge $\{0,7\}$. Begin the priority list with

$$
01,\ \{7,8\},\ 23,\ \{9,10\},\ 45,\ \{11,12\},\ 56,\
\{12,13\},\ 12,\ 34,\ 06 ,
$$

where $ij$ denotes the edge on the single-digit vertices $i,j$. At $56$ the induced endpoint graph first contains an odd cycle and has thirteen vertices. At $06$ the listed edges first complete an odd cycle. All fourteen vertices have appeared, and deleting $06$ leaves the other odd cycle. The general odd-girth-seven case remains open.

**[Computation]** For the displayed order followed by the remaining edges in lexicographic order and the vertices in numerical order, the maximum over all $2^{14}$ intersections is two. As a girth-five control the accepted checker gives $68/32=17/8$ on $C_5$. [Checker](s7_girth7.py) · [Results](logs/s7_girth7.log)

**[Exact computation]** On $C_7$, rotation puts the last edge at $\{6,0\}$. The checker tries all $6!$ remaining edge orders. It groups all $7!$ vertex orders by their choices on *every* nonempty independent subset, giving 1,512 distinct profiles. These determine the entire winner function once the edge order is fixed. Integer addition in disjoint 16-bit fields sums the true pivot counts for all profiles. Every count and scaled comparison fits below $2^{15}$ in its field. The test covers all $3^7$ patterns and all their splits for all 25,401,600 labelled rules. On proper supports it checks the two independent colour classes separately. Three fields are also compared to scalar winner and pivot tables for every normalized edge order. A separate direct permutation of all 40,320 projected tails checks the recurrence on a prefix requiring it. [Exhaustive checker](s7_girth7.py) · [Certificate and log](logs/s7_girth7.log)

**[Computation]** Six graphs of odd girth seven on 11–14 vertices each receive 100 seeded random edge/vertex orders and one prescribed cycle-first order. Each order receives 200 different sampled full-support intersections plus endpoint cases, and another 200 three-state patterns with proper support. Four graphs have a unique seven-cycle, with an attached path, a square and a leaf, a $K_{2,3}$, or two squares. The other two graphs have two seven-cycles, overlapping or joined by a bridge. All 24,025,432 splits of the selected patterns are enumerated. On the full support the checker tests the actual conditional sums, the probabilities of the required absences in §2, the multiplicities of the compensating assignments, and the small-support bounds at fixed exteriors whenever their hypotheses hold. It also measures the actual S7 sum on the sampled proper supports and orders outside (1). The deterministic log gives counts separately for each graph. [Sample and seed](logs/s7_girth7.log)

**[Computation]** Run the following command in this directory to reproduce the log.

~~~sh
/usr/bin/time -f 'exit_code=%x' python3 -IB s7_girth7.py
~~~

**[Cited: offline Erdős #530 literature]** The Sidon problem motivating this rank facet has a strict upper coefficient due to Phal–Gemini. Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$. The October 2026 *sidon-palomar* report is the earliest proof of $2/(3\sqrt3)$ in the supplied collection, and Park also proves this coefficient. The graph results here concern the rank facet. The literature comparison used the supplied offline papers. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
