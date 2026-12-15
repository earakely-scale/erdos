# The S7 split bound at odd girth seven

**[Proved on paper]** If a finite graph has exactly one odd cycle and its length is at least seven, S7 holds for every edge-first priority rule, on every support. The graph can have arbitrarily many vertices and even cycles. Consequently the rank facet $x(V)\le2$ holds on its complement for every randomized maximum-cardinality rule at arbitrary independent retentions.

**[Proved from exact computation]** There is also a result for graphs with arbitrarily many odd cycles. Fix a support and its edge order in a graph of odd girth at least seven. Read edges until the **induced graph on their endpoints** first becomes non-bipartite. If this induced graph has at most eight vertices, S7 holds on the support for every choice of the remaining priorities. This covers every occurrence of $C_7$ as the first such graph, including occurrences inside graphs of unbounded order.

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

**[Proved from exact computation]** The enumeration exhausts $J$ and the proof allows arbitrary remaining vertices, edges, vertex priorities and exterior assignments. It therefore proves the second stated result for graphs of every order. [Recurrence and exhaustive check](s7_prefix_extension.py) · [Reproduction log](logs/s7_girth7.log)

## 4. Scope and checks

**[Cited: S7girth11.md §4]** For a given pattern, the odd-girth-nine proof applies whenever the first non-bipartite induced endpoint graph $J$ has odd girth at least nine, even if the full graph has a seven-cycle. Together with §3, this leaves only patterns in which $J$ contains a seven-cycle and has at least nine vertices. The paper criterion (1) covers some of these as well. [Odd-girth-nine proof](S7girth11.md)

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
