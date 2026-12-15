# S7 for two seven-cycles joined by a bridge or sharing a vertex

**Theorem [proved from exact computation].** Let $H$ consist of two seven-cycles joined by a bridge ($B$, 14 vertices) or sharing exactly one vertex ($F$, 13 vertices). Every edge-first priority rule on $H$ satisfies S7 on every support. The maximum split average is exactly 2 on each graph. Consequently, for independent retention probabilities $\pi_v$, the selection marginals $p_v$ of every randomized maximum-cardinality independent-set rule on $\bar H$ satisfy
\[
  \sum_{v:\,\pi_v>0} (2-\pi_v)p_v^2/\pi_v\le 2 .
\]
The finite certificate covers all $15!$ edge orders on $B$ and all $14!$ on $F$. The rank inequality follows by the two-copy and convexity argument. [Certificate and witnesses](logs/s7_twocycles_check.log) · [Rank reduction](S7graphs.md#rank-inequality-at-arbitrary-retentions-proved)

**Theorem [proved on paper in §3].** On a support in a larger graph, S7 holds whenever the first non-bipartite induced graph on the endpoints seen in the edge order is isomorphic to $B$ or $F$. This applies to every continuation of the order. The general odd-girth-seven case remains open.

## 1. The exact certificate

For disjoint sets $I,D$ put $R=I\cup D$. A split $S\subseteq D$ gives $X=I\cup S$ and $Y=I\cup(D\setminus S)$. The priority list contains all edges followed by all singletons. The rule $f$ selects its first contained structure, with $f(\varnothing)=\varnothing$. Write $P(X)=\{v:v\in f(X\cup\{v\})\}$ and $K=P(X)\cap P(Y)\cap R$. S7 means $\mathbb E_S|K|\le2$ for $S$ uniform.

**[Proved]** Restricting the graph and the priority lists to $R$ preserves $K$. The only simple cycles of $B$ and $F$ are the two specified cycles. A cycle cannot cross a bridge, and a simple cycle that entered both components of $F$ minus its common vertex would have to visit that vertex twice. The two cycles together use every vertex. Thus every proper support is bipartite or contains a unique seven-cycle. The bipartite swap bound and the unique-odd-cycle theorem cover all such supports and orders. It remains to certify $R=V(H)$. [Locality and bipartite supports](S7graphs.md#splits-and-the-edge-order-bound-proved) · [Unique odd cycle](S7girth7.md)

**[Cited, S7graphs.md]** At full support the copies cannot both be edgeless. If both contain edges, put $b(X,Y)=|K|$. If $X$ is edgeless, put
\[
 b(X,Y)=\mathbf1_{X\cap P(Y)\ne\varnothing}+|f(Y)\setminus X|.
\]
Use the symmetric expression when $Y$ is edgeless. Every vertex order satisfies $|K|\le b(X,Y)$, and $b$ depends only on the edge order $E$. If $I$ meets the first edge $e_1$, one copy contains $e_1$ and $b\le2$ split by split. With $I=V$ the actual value is 2 for every edge and vertex order. For the other intersections the full objective of the search is
\[
 F(E)=\max_{I\cap e_1=\varnothing} 2^{-|V\setminus I|}\sum_{S\subseteq V\setminus I} b(X,Y).
\]
[Edge-order bound](S7graphs.md#splits-and-the-edge-order-bound-proved) · [Full objective and earlier search](S7search.md)

**[Exact computation]** Let $n$ and $m$ be the vertex and edge counts of $H$. The checker takes one representative of each orbit of $(I,e_1)$ under its automorphisms and verifies that the orbits cover all $m2^{n-2}$ labelled pairs. For each representative it accounts for exactly $(m-1)!$ completions. A search node fixes a prefix of the edge order. Once a copy contains a prefix edge, its pivot set is determined. For an unresolved edged copy $x$, the upper bound for its overlap with a possible pivot mask $p$ is the number of vertices of $p$ outside $x$ adjacent to $x$, plus the maximum number of vertices of $p$ on an edge in $x$. The latter is 2 if $x\cap p$ contains an edge, 1 if it meets an endpoint of an edge in $x$, and 0 otherwise. The checker now evaluates this same formula on demand, avoiding a table of $4^n$ entries. Whenever the average of the split bounds is at most the best value already attained, the checker counts all permutations of the unused edges at once. Every comparison uses integers. [Proof of pruning](S7graphs.md#complete-graph-and-order-enumeration-proved) · [C checker](s7_graphs.c)

| $H$ | Labelled edge orders | Labelled $(I,e_1)$ pairs | Pair orbits | Completions counted over representatives | Prefix nodes | $\max_E F(E)$ |
|---|---:|---:|---:|---:|---:|---:|
| $B$ | 1,307,674,368,000 | 61,440 | 9,018 | 786,173,830,041,600 | 615,817 | 2 |
| $F$ | 87,178,291,200 | 28,672 | 4,176 | 26,004,038,860,800 | 284,008 | 2 |

**[Proved]** There are also equalities with both endpoints of the first edge unshared. On either graph, start with $ab$ and put $ac,bd$ next in either order, where $c,d$ are distinct. The tail and the vertex order are arbitrary. Take $I$ containing $c,d$ and avoiding $a,b$. If $a,b$ are together, their copy has pivot set $\{a,b\}$ and either one, when forced into the other copy, completes its flank. If they are separated, the two winners are $ac,bd$. Forcing either missing top endpoint wins $ab$, and each shared flank endpoint loses in one copy. In both cases $K=\{a,b\}$ and $b(X,Y)=2$ on every split. Both graphs admit such flanks at every choice of their first edge. [Tight family on the cycles](S7search.md)

## 2. The published bridge order and the local search

Number the cycles of $B$ by $0,\ldots,6$ and $7,\ldots,13$ in cyclic order and put the bridge at $\{0,7\}$. For $F$, identify 7 with 0 and relabel $8,\ldots,13$ as $7,\ldots,12$. In the tables and logs an edge index is its zero-based position in the lexicographically sorted list of endpoint pairs.

**[Exact computation]** The bridge order in S7girth7.md §4 has edge indices $(0,8,4,11,6,13,7,14,3,5,1,2,9,10,12)$ and increasing vertex priority. Its first non-bipartite induced endpoint graph has 13 vertices. On this rule the direct pivot calculation gives maximum **2** over all $3^{14}=4{,}782{,}969$ patterns and all $4^{14}=268{,}435{,}456$ oriented splits. For example, the pattern $I=\varnothing$, $D=\{10,11,12,13\}$ gives a sum of 32 on 16 splits. On full support the maximum over all 16,384 intersections is also 2. Once $I$ avoids the endpoints 0 and 1 of the first edge, the actual maximum is only **1**, attained at $I=\{7,8\}$ with sum $4096$ on $4096$ splits. The edge-order objective is exactly 1 as well, with 1,024 maximizing intersections. [Published edge order](S7girth7.md#4-scope-and-checks) · [Direct counts](logs/s7_twocycles_check.log)

**[Computation]** The hill-climbs evaluate $F(E)$ on all eligible intersections and all their splits for each tested list. Each of the two first-edge endpoints has two exclusive assignments, and every other vertex has three assignments. This gives $4\cdot3^{12}=2{,}125{,}764$ oriented splits per order on $B$ and $4\cdot3^{11}=708{,}588$ on $F$. Each restart begins with the published order (contract the bridge for $F$), a random member of the tight family in §1, or a uniformly random order. There are 32 starts of each kind per graph. The first 64 proposals are random transpositions or directed insertions in any list position, including the first. Equal or better scores are accepted, with a one-in-eight chance of accepting a worse proposal during the first half. Each subsequent step considers the whole insertion and transposition neighbourhood and takes a best strict improvement until none exists. The secondary keys alternate between runner-up then multiplicity and multiplicity then runner-up. The program also recomputes each terminal witness by constructing the winners with increasing vertex priority and enumerating its oriented splits. CPU seconds include the Python search and its C scorer. [All terminal orders, witnesses and seeds](logs/s7_twocycles_search.log)

| Graph | Objective | Restarts | Distinct edge lists | Lists with $F(E)=2$ | Largest $F(E)$ | Terminal $F(E)$ (count) | CPU seconds |
|---|---|---:|---:|---:|---:|---:|---:|
| $B$ | Full $F(E)$ | 96 | 58,811 | 30,336 | 2 | 2 (96) | 127.186 |
| $F$ | Full $F(E)$ | 96 | 50,783 | 25,647 | 2 | 2 (96) | 40.943 |

**[Computation]** The 96 terminal orders on each graph are distinct. Every one attains the true average 2 at its logged intersection with increasing vertex priority. For example, the first terminal on $B$ begins with $\{2,3\},\{3,4\},\{1,2\}$ and has sum $8192$ on $4096$ splits at $I=\{1,4\}$. The first on $F$ begins with $\{0,6\},\{5,6\},\{0,7\}$ and has sum $4096$ on $2048$ splits at $I=\{5,7\}$. Both belong to the tight family in §1. The control on the published $C_{13}$ order reproduces its true count $4096/2048=2$. On $C_5$ the checker obtains the true violation $68/32=17/8$ and the edge-order bound $72/32=9/4$. [Terminal orders and controls](logs/s7_twocycles_search.log)

## 3. When either graph occurs inside a larger support

**[Proved]** Work on the induced graph of the given support, and let $e_*$ be the first edge whose addition makes the induced graph on all endpoints seen so far non-bipartite. Suppose that graph $J$ is $B$ or $F$. Let $L$ be the ordered list strictly before $e_*$ and $U$ its endpoints. The induced graph on $U$ is bipartite. At most two vertices of $J$ were introduced by $e_*$, so $|U|\ge11$. Every vertex of $(U,L)$ meets an edge, hence its spanning-forest size $r$ is at least $\lceil|U|/2\rceil\ge6$. The maximum degree is at most four, and
\[
 \sum_{v\in U}(\deg_L(v)-2)_+\le2 .
\]
Indeed $B$ has two vertices of degree three and $F$ one of degree four, with every other degree two.

**[Cited, S7girth11.md §§1–2]** Let $A_1,A_2$ be the independent colour classes on $U$. If $I$ meets $U$, some $L$-edge belongs to a copy on every split, so all common pivots are in $U$ and the two clique swaps suffice. Otherwise the vertices of $U$ have independent, exclusive fair assignments. Let $T$ be the event that every $L$-edge separates. Then $\Pr(T)=2^{-r}$. For each class $A_j$, the swap sends splits with two pivots in $A_j$ injectively to splits with zero. Write $Z_j$ for the indicator of a zero outside this image. The separating-split estimate is
\[
 \mathbb E|K|\le 2+2\cdot2^{-r}
    -\mathbb E[(Z_1+Z_2)\mathbf1_{T^c}].
\]
This estimate and the events below use only the bipartiteness of the induced graph on $U$ and the ordered edges of $L$. [Separating-split estimate and unmatched-zero events](S7girth11.md)

**[Proved]** Write $e_1,e_2,e_3$ for the first three edges. If $e_1,e_2$ are disjoint and $e_3$ meets their union in at most one vertex, the opposite-edge event of S7girth11.md §2 supplies an unmatched zero off $T$ of probability at least $1/16$. The event puts $e_1,e_2$ in opposite copies and $e_3$ in one copy. For a colour avoiding the shared endpoint, the inverse swap would split the first two edges and leave $e_3$ intact, missing the exchanged vertex. This probability suffices since $r\ge6$. [Opposite-edge event](S7girth11.md#2-two-events-from-the-edge-order)

**[Proved]** This case also covers the full-support bridge order in §2 directly. Its first six edges form a matching on a bipartite induced set $U$ of twelve vertices, the two cycles with vertices 6 and 13 omitted. Here $r=6$ and the first three edges are disjoint. The same argument works with those six edges in any order and with any subsequent priorities.

**[Proved]** Otherwise choose $u\in e_1\setminus e_2$ with an $L$-neighbour in $e_2$. If the first two edges meet, choose the unshared endpoint of $e_1$. If they are disjoint, $e_3$ joins them and supplies this neighbour. The graph is triangle-free on $U$, so exactly one endpoint of $e_2$ neighbours $u$. Let $W=N_L[u]\cup e_2$, with $w=|W|=\deg_L(u)+2\le6$. The star at $u$ together with $e_2$ is a tree on $W$. Extending it to a spanning forest must cover every vertex of $U\setminus W$, at most two per added edge. As $|U\setminus W|\ge5$, this gives $r\ge(w-1)+3=w+2$.

**[Proved]** There are at most four edges from $W$ to its exterior. The sum of the $L$-degrees on $W$ is at most $2w+2$, and the internal tree accounts for $2(w-1)$ of this sum. At least one of the five or more exterior vertices therefore has no neighbour in $W$. Its incident $L$-edge $h$ is disjoint from $W$. Put all of $W$ exclusively in one copy and both ends of $h$ in the other. This event has probability $2^{1-w}/4=2^{-w-1}\ge 2\cdot2^{-r}$. It is off $T$ and gives an unmatched zero for the class of $u$ by the star event of S7girth11.md §2. The copy containing $W$ wins $e_1$. Forcing $u$ in the other copy leaves $h$ available there, and every edge of $L$ incident with $u$ has its other endpoint in $W$. An inverse swap would have to remove $u$ from the first copy, which still contains $e_2$ and wins it, missing the incoming vertex. All swaps and prescribed assignments use only vertices of $U$, so the estimate also holds with the exterior assignments fixed. [Star event](S7girth11.md#2-two-events-from-the-edge-order) · [Conditioned swap](D.md)

## Reproduction

Run the two commands in this directory with Python 3 and a C compiler supporting the GCC/Clang population-count builtins. The first command compares the Python definition and C evaluator on all 24,576 actual and upper-bound sum pairs from one shuffled rule on each graph. It also checks every possible preceding edge set $L$ when $J=B$ or $F$. There are 25 sets on $B$ and 85 on $F$, with 200 and 640 eligible connected stars respectively. Append `--list-attainers` to the search command to print every tested list with $F(E)=2$ and one maximizing intersection. CPU measurements vary by machine. [Driver](s7_twocycles.py) · [Exact checks](logs/s7_twocycles_check.log) · [Search log](logs/s7_twocycles_search.log)

~~~sh
/usr/bin/time -f 'exit_code=%x' python3 -IBu s7_twocycles.py check
/usr/bin/time -f 'exit_code=%x' python3 -IBu s7_twocycles.py search
~~~

The background Sidon bounds in the supplied offline literature are the strict upper coefficient of Phal–Gemini and the lower coefficient $1/(3\sqrt3)$ of Bailleul–Riblet. The October 2026 *sidon-palomar* report gives the earliest proof of $2/(3\sqrt3)$ in that collection, and Park also proves this coefficient. The results above concern the rank facet. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
