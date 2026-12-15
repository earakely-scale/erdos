# The S7 split bound at odd girth seven

**[Proved on paper]** If a finite graph has exactly one odd cycle and its length is at least seven, S7 holds for every edge-first priority rule, on every support. The graph can have arbitrarily many vertices and even cycles. Consequently the rank facet $x(V)\le2$ holds on its complement for every randomized maximum-cardinality rule at arbitrary independent retentions.

**[Proved from exact computation]** Fix a support and its edge order in a graph of odd girth at least seven. Read edges until the **induced graph on their endpoints** first becomes non-bipartite. If this induced graph has at most nine vertices, S7 holds on the support for every choice of the remaining priorities. Sections 3 and 3b cover the cases containing a seven-cycle, including all 18 nine-vertex stopping graphs. The result applies inside graphs of unbounded order. [Odd-girth-nine case](S7girth11.md)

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

## 4. Scope and checks

**[Cited: S7girth11.md §4]** For a given pattern, the odd-girth-nine proof applies whenever the first non-bipartite induced endpoint graph $J$ has odd girth at least nine, even if the full graph has a seven-cycle. Together with §§3–3b, this leaves only patterns in which $J$ contains a seven-cycle and has at least ten vertices. The paper criterion (1) covers some of these as well. [Odd-girth-nine proof](S7girth11.md)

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
