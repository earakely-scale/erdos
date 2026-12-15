# S7 on every graph of odd girth at least nine

**Theorem [proved on paper].** Let $H$ be a finite simple graph in which every odd cycle has length at least nine. Give its edges any strict priority order, followed by its vertices in any strict order. On a set $Z$, let $f(Z)$ select the first contained edge, or the first contained vertex as a singleton when $Z$ is edgeless, with $f(\varnothing)=\varnothing$. Put $P(Z)=\{v:v\in f(Z\cup\{v\})\}$. For disjoint $I,D\subseteq V(H)$ and $R=I\cup D$,

$$
\sum_{S\subseteq D}|P(I\cup S)\cap P(I\cup(D\setminus S))\cap R|
\ \le\ 2\cdot 2^{|D|}.
$$

**Corollary [proved using S7graphs.md, “Rank inequality at arbitrary retentions”].** On $\bar H$, every randomized maximum-cardinality independent-set rule satisfies $\sum_{v:\pi_v>0}(2-\pi_v)p_v^2/\pi_v\le 2$ for independent vertex retentions of arbitrary probabilities $\pi_v$, where $p_v$ is the selection marginal. The cited reduction averages the split inequality for each generic rule and uses convexity on the marginal polytope. [Two-copy reduction](S7graphs.md#rank-inequality-at-arbitrary-retentions-proved)

## 1. Unmatched zeros on separating splits

**[Cited: S7beyond.md §1 and S7graphs.md, “Splits and the edge-order bound”]** Restrict to $H[R]$, so $R=V(H)$. For a uniform split write $X=I\cup S$, $Y=I\cup(D\setminus S)$ and $K=P(X)\cap P(Y)$. A pivot already in a copy belongs to its winner, so $K\subseteq f(X)\cup f(Y)$. For an independent set $A$, the splits with two common pivots in $A$ inject into the splits with zero by exchanging the assignments of those two vertices. To invert the swap, one must exchange the unique $A$-vertices of the two current winners, each exclusive to its own copy. Write $Z_A$ for the indicator of a split with zero common $A$-pivots outside this image. The swap gives

$$
\mathbb E|K\cap A|=1-\mathbb E Z_A .
$$

Two independent classes settle the bipartite case. [Swap and its inverse](S7graphs.md#splits-and-the-edge-order-bound-proved) · [Unmatched-zero identity](S7beyond.md#1-a-bipartite-set-chosen-by-the-priority-order)

**[Cited: S7beyond.md §1]** Otherwise stop at the first edge $e_*$ for which the induced graph on all endpoints seen is non-bipartite. Let $F$ be the ordered list of edges strictly before $e_*$ and $U=V(F)$. Choose a bipartition $A,B$ of the **induced** graph $H[U]$. Let $C$ be a shortest odd cycle in $J=H[U\cup e_*]$, of length $\ell$, and put $L=|C\cap U|\ge\ell-2$. An edge separates when its endpoints lie exclusively in opposite copies. Let $T$ be the event that every edge of $F$ separates. If an $F$-edge is contained in a copy, forcing any vertex outside $U$ there still selects an $F$-edge. Thus $K\setminus U$ is empty off $T$. If $I$ meets $U$, $T$ is impossible and the two independent classes suffice again. [Stopping rule and separation count](S7beyond.md#1-a-bipartite-set-chosen-by-the-priority-order)

**[Proved]** Henceforth every vertex of $U$ has its own fair assignment to one copy. Write $c$ for the number of components of $(U,F)$ and $r=|U|-c$ for its spanning-forest size. On $T$ the assignments are precisely its $2^c$ proper colourings, so $\Pr(T)=2^{-r}$. Every component has at least two vertices, giving $r\ge\lceil L/2\rceil\ge4$.

**[Proved]** On $T$, every $u\in U$ belongs to the pivot set of its *opposite* copy. Forcing it activates an incident $F$-edge, and every $F$-edge then available contains $u$. Consequently

$$
K\cap U=(f(X)\cup f(Y))\cap U \qquad\text{on }T.
$$

If the winners meet $t$ of the two classes $A,B$, each missed class gives an unmatched zero. Neither winner contains a vertex with which to invert its swap. The winner union has at most four vertices, including at least $t$ in $U$. Therefore $|K\setminus U|-(Z_A+Z_B)\le (4-t)-(2-t)=2$ on $T$. Adding the two swap identities gives

$$
\mathbb E|K|\ \le\ 2+2\cdot2^{-r}
  -\mathbb E\big[(Z_A+Z_B)\mathbf1_{T^c}\big]. \tag{1}
$$

It suffices to find unmatched zeros off $T$ with total probability $2\cdot2^{-r}$, counting once per class per split. For the prescribed $C_{11}$ order in S7beyond.md §4, its old events already supply $21/256$, above the new allowance $2/32=16/256$. [Earlier obstruction](S7beyond.md#4-scope-and-finite-checks)

## 2. Two events from the edge order

**[Proved]** Write $e_1,e_2,e_3$ for the first three edges. For an endpoint $u$ of $e_1$, suppose $g$ is the first edge of $F$ avoiding $u$. Set $W_u=N_F[u]\cup g$ and $m_u=|W_u|$. Consider the event $E_u$ that $W_u$ lies in one copy $Q$ and the other copy contains an $F$-edge. Then $P(Q)=e_1$. In the other copy, forcing $u$ leaves an $F$-edge available and all its $F$-neighbours absent. Thus $u$ is the only candidate of its class on $e_1$ and fails to be common. An inverse swap must remove $u$ from $Q$ and bring in a vertex $s$ from the other copy. The old $Q$ still contains $g$, and all earlier edges require $u$. Its winner is $g$, which misses $s$. This certifies an unmatched zero for the class of $u$. Taking the first edge *avoiding* $u$ extends the event of S7beyond.md §2 to both endpoints of $e_1$. [Earlier event](S7beyond.md#2-splits-outside-the-swap-image)

**[Proved]** The two orientations of $W_u$ have probability $2^{1-m_u}$. Conditional on either, an edge of $F$ disjoint from $W_u$ lies in the opposite copy with probability $1/4$. Two distinct such edges give probability at least $3/8$ for their union of events, by inclusion-exclusion. Two disjoint edges give $7/16$. In particular, one available edge gives $\Pr(E_u)\ge2^{-m_u-1}$.

**[Proved]** If $e_1,e_2$ are disjoint, let $O$ place them entirely in opposite copies. Then $\Pr(O)=1/8$. The copy containing $e_1$ has pivot set $e_1$, and forcing either of its endpoints into the other copy leaves $e_2$ the winner. Thus $K=\varnothing$. For each class the only possible inverse exchanges its representatives on $e_1,e_2$, splitting both edges. Suppose $e_3$ meets their union in at most one vertex. Choose the class avoiding that vertex, choosing either class if $e_3$ is disjoint. Whenever $e_3$ is monochromatic on $O$, it stays intact after the exchange and wins in its old copy. It misses the vertex exchanged into that copy. This supplies an unmatched zero of probability $(1/8)(1/2)=1/16$, sufficient when $r\ge5$. If all three edges are disjoint, the event works for both classes.

## 3. The connected star and the cycle length

**[Proved]** In the other configuration, either $e_1,e_2$ meet or $e_3$ joins the two disjoint edges. Choose $u\in e_1\setminus e_2$ with a neighbour in $e_2$ through $F$. In the first case take the unshared endpoint of $e_1$, in the second take its endpoint on $e_3$. Write $e_1=uv$. Exactly one endpoint of $e_2$ neighbours $u$ in $F$, since a triangle is impossible. Write $w$ for its other endpoint. The first edge avoiding $u$ is $e_2$. Its forced set $W=W_u=N_F[u]\cup\{w\}$ has size $m=d_u+2$, where $d_u=\deg_F u$. The star at $u$ together with $e_2$ is a tree on $W$.

**[Proved]** An even walk in $J$ between distinct vertices of $C$ has length at least that of their even arc on $C$. Concatenation with the odd arc gives an odd closed walk, which contains an odd cycle of length at least $\ell$. Traversing $C$ two vertices at a time also gives a cycle of length $\ell$. Thus a collection of cycle vertices connected pairwise by even walks of length at most $2d$ has diameter at most $d$ in this latter cycle. For $d=1,2$ and $\ell\ge9$, it has at most $d+1$ vertices. Indeed, relative to one of them use coordinates in $[-d,d]$. If their span exceeded $d$, the arc the other way between the extremes would have length at least $\ell-2d>d$ as well.

**[Proved]** At most two $F$-neighbours of $u$ lie on $C$, by the even-walk bound with $d=1$. Hence $|C\cap W|\le4$, including $u,w$. The closed $F$-neighbourhood of $W$ lies in the union of two sets. One contains $u$ and all endpoints of length-two walks from $u$. The other is $N_F(u)\cup N_F(w)$. Within each set, every pair is joined by an even walk of length at most four, using the two-edge path from $u$ to $w$ for the second set. Their union meets $C$ in at most six vertices. Of the $L\ge7$ cycle vertices in $U$, one lies outside this closed neighbourhood. Any incident $F$-edge there is disjoint from $W$.

**[Proved]** Extend the tree on $W$ to a spanning forest of $(U,F)$. Each cycle vertex in $U\setminus W$ must meet an added edge, and each added edge covers at most two. Hence

$$
r\ge m-1+\left\lceil (L-4)/2\right\rceil .
$$

If $r\ge m+2$, the one disjoint edge and §2 give $\Pr(E_u)\ge 2^{-m-1}\ge2\cdot2^{-r}$. **This completes the proof for $\ell\ge11$**. Indeed $L\ge9$ gives $r\ge m+2$ here and $r\ge5$ in the opposite-edge case.

**[Proved]** For $\ell=9$, the remaining connected case has $r=m+1=d_u+3$. There are at least three vertices outside $W$ and at most four, since the two added forest edges cover them all. For $h=|U\setminus W|$ we have $c=h-1\ge2$. Thus a whole component with an edge lies outside the component of $W$. The two stars at $u,v$ form a tree with $d_u+d_v-1$ edges. Their vertices are $N_F(u)\cup N_F(v)$, meeting $C$ in at most four by the even-walk bound. At least two forest edges must be added, so $r\ge d_u+d_v+1$ and $d_v\le2$.

**[Proved]** Let $g$ be the first $F$-edge avoiding $v$, which exists by the outside component. If $e_2$ contains $v$ and $g$ is disjoint from $e_1\cup e_2$, put all three vertices of $e_1\cup e_2$ in one copy and $g$ in the other. This event has probability $1/16$. Forcing $u$ in the other copy leaves $v$ absent and $g$ the winner. Removing $u$ from the first copy in a putative inverse leaves $e_2$ the winner, missing the incoming vertex. This certifies a zero for the class of $u$, sufficient for $r\ge5$.

**[Proved]** In the remaining cases $g$ belongs to the component of $W$. Indeed, if it belonged elsewhere, $e_2$ would have to contain $v$ and the preceding construction would apply. The set $W_v=N_F[v]\cup g$ has size $m_v\le d_v+3\le5$. An edge in the outside component is disjoint from $W_v$. Now $\Pr(E_u)\ge2^{-r}$ and $\Pr(E_v)\ge2^{-m_v-1}$. The endpoints lie in different classes. For $r\ge6$ this supplies the full $2\cdot2^{-r}$. For $r=5$ it also suffices if $m_v\le4$. If $r=5$, $m_v=5$ and at least two $F$-edges are disjoint from $W$, §2 gives $\Pr(E_u)\ge 2^{1-4}(3/8)=3/64$ and $\Pr(E_v)\ge1/64$, again sufficient.

## 4. The two small forest ranks at length nine

**[Proved, $r=4$]** There are seven or eight endpoints. With eight, $F$ consists of four disjoint edges. With seven, its three components are a three-vertex path and two single edges. If the first three edges are disjoint, the event in §2 gives $1/16$ in each class. If the first two meet, they form the three-vertex path. For its leaf $u\in e_1\setminus e_2$, both single edges are disjoint from $W_u$, giving $\Pr(E_u)=(1/4)(7/16)=7/64$. For the centre $v$, the first single edge is the first edge avoiding $v$. The other single edge gives $\Pr(E_v)=(1/16)(1/4)=1/64$. Both totals reach $2\cdot2^{-4}$.

**[Proved, $r=4$ continued]** In the remaining order, $e_1,e_2$ are disjoint, $e_3$ shares exactly one vertex $b$ with them, and $e_4$ is disjoint from all three. On $O$ the class avoiding $b$ already receives an unmatched zero whenever $e_3$ is monochromatic. For every assignment on $O$, exactly one of the two inverse exchanges splits $e_3$. Its endpoint $b$ stays in its original copy for one class and moves for the other. Whenever $e_4$ is monochromatic, it wins in its old copy for the exchange splitting $e_3$, and misses both exchanged vertices. If both $e_3$ and $e_4$ are monochromatic the two credits belong to different classes. The conditional expectations add to $1/2+1/2=1$, giving $1/8$ after multiplying by $\Pr(O)$.

**[Proved, last $r=5$ case]** Here $m=4$, $m_v=5$, and exactly one edge $h_0$ is disjoint from $W$. There are three outside vertices, since four would give two whole components outside $W$. The component outside $W$ is the single edge $h_0$. Thus $|U|=7$, and every vertex of $U$ belongs to the nine-cycle $C$. The two missing vertices are the endpoints of $e_*$ and are consecutive on $C$, because a chord of a shortest odd cycle splits off a shorter odd cycle. Hence $H[U]$ is a path. The component of $F$ on the five other vertices is a five-vertex path.

**[Proved]** We have $d_v=2$ and $g$ is disjoint from $N_F[v]$, since $m_v=5$. If $v\in e_2$, the $1/16$ event of §3 applies. Otherwise $e_1,e_2$ are disjoint and $g=e_2$ lies in the five-vertex path. Every edge of that path meets the closed neighbourhood of its centre. Thus $v$ is an off-centre vertex of degree two and $u$, also of degree two, is the centre. Write the path as $a,v,u,b,d$. Then $e_1=vu$, $e_2=bd$, and $u,d$ have the same colour. Put $e_1$ and $h_0$ in one copy, $e_2$ and $a$ in the other. This is an event on $O$ of probability $2/2^7=1/64$. The inverse for the class of $u$ must exchange $u,d$. In the old copy containing $v,d$, the only contained $F$-edge is $h_0$, which misses $d$. This certifies another unmatched zero. The event is disjoint from the star events because both star events put $e_1,e_2$ together. Their probabilities total at least $1/32+1/64$, and the additional $1/64$ reaches $2\cdot2^{-5}$.

**[Proved]** Equations (1) and the event bounds establish the theorem for every order and pattern. It is enough for the stopped induced graph $J$ of a particular pattern to have odd girth at least nine. At length seven, the construction guarantees only five cycle vertices in $U$, while the closed neighbourhood estimate in §3 allows six. The general length-seven case remains outside this proof.

## 5. An independent finite count

**[Proved]** The two small ranks also admit a check using only the ordered prefix. For an exclusive assignment $x\sqcup y=U$ in which both copies contain prefix edges, let $s,t$ be the representatives of a fixed colour on the two winners. Its common-pivot count is zero precisely when forcing $s$ in $y$ and $t$ in $x$ selects neither forced vertex. Exchange $s,t$. If either old copy contains a prefix edge and its prefix winner misses the exchanged-in vertex, this zero is unmatched for every continuation. Count one incidence for each colour passing this test. The assignments counted are off $T$, so $2\cdot 2^c$ incidences suffice by (1).

**[Proved]** For $r=4,5$, $7\le |U|\le 2r$. Partition $|U|$ into $c=|U|-r$ component sizes at least two. At $|U|=7$ the path argument in §4 makes every component a path. For larger $|U|$ the partitions require components of order at most four. The connected bipartite graphs of order four are $P_4$, the star $K_{1,3}$ and $C_4$. This gives the following complete list of candidates, allowing every proper two-colouring of $F$.

**[Exact computation]** The checker tries every permutation of the edges and every colouring up to a global exchange of colours. It sums the incidences over all assignments, using symmetry between the copies. The minimum in every row exceeds $2\cdot2^c$. As a separate check on the paper argument, it extends each listed prefix shape to a graph of odd girth nine, verifies the odd girth, and checks the §2–4 event probabilities against the inverse test for every listed order and colouring. Here $E$ denotes one edge and $+$ denotes disjoint union. [Enumeration and split checker](s7_girth11.py) · [Deterministic output](logs/s7_girth11.log)

| $F$ | $r$ | Edge orders | Colourings | Minimum incidences | $2\cdot2^c$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $P_3+2E$ | 4 | 24 | 4 | 32 | 16 |
| $4E$ | 4 | 24 | 8 | 124 | 32 |
| $P_5+E$ | 5 | 120 | 2 | 14 | 8 |
| $P_4+P_3$ | 5 | 120 | 2 | 16 | 8 |
| $P_4+2E$ | 5 | 120 | 4 | 52 | 16 |
| $K_{1,3}+2E$ | 5 | 120 | 4 | 80 | 16 |
| $C_4+2E$ | 5 | 720 | 4 | 52 | 16 |
| $2P_3+E$ | 5 | 120 | 4 | 86 | 16 |
| $P_3+3E$ | 5 | 120 | 8 | 248 | 32 |
| $5E$ | 5 | 120 | 16 | 820 | 64 |

## 6. Checks against the full priority rule

**[Computation]** On the prescribed $C_{11}$ order, all 177,147 choices of $(I,D)$ pass after enumerating their 4,194,304 splits. At full support and $I=\varnothing$ there are 64 separating splits, with 48 outside pivots and 16 unmatched-zero incidences on those splits. The opposite-edge event supplies exactly $1/16$. The actual average is $115/128$. Prescribed orders on $C_9$ and on $C_9$ with a leaf exercise every small-rank event and both branches with $r=m+1=6$. The $C_5$ control reproduces $68/32=17/8$. [Counts and orders](logs/s7_girth11.log) · [Fixtures](s7_girth11.py)

**[Computation]** Each graph below received 100 distinct seeded random edge orders, an independently shuffled vertex order for each, and 200 distinct random full-support intersections per order. The checker adds the empty and full intersections and $V\setminus U$. It enumerates every split of each selected pattern. Using the winner, pivot and swap routines imported from the earlier work, it checks the inverse swap against the actual winners, the separation bound, each event's exact probability on $U$, and the final per-pattern sum. The maximum average on each graph is two. [Exact run log](logs/s7_girth11.log) · [Earlier routines](s7_beyond.py)

| Graph | Odd girth | Vertices | Patterns | Splits |
| --- | ---: | ---: | ---: | ---: |
| $C_{11}$ with a leaf | 11 | 12 | 20,285 | 3,101,162 |
| $C_{11}$ with a second three-edge path from 0 to 3 | 11 | 13 | 20,295 | 4,971,058 |
| $C_{11}$ with two doubled vertices and a leaf | 11 | 14 | 20,297 | 7,831,894 |
| $C_9$ with a doubled vertex | 9 | 10 | 20,240 | 1,267,454 |
| $K_4$ with every edge replaced by a three-edge path | 9 | 16 | 20,299 | 20,273,854 |

**[Proved]** In the last graph the four subdivided triangles have length nine and empty common intersection. Every other simple cycle projects to a four-cycle of $K_4$ and has length twelve. This gives a graph covered by the theorem in which deleting any one vertex leaves an odd cycle.

**[Computation]** Run the following command from this directory to reproduce the log. The option `--finite-only` runs just the ten-row enumeration.

~~~sh
/usr/bin/time -f 'exit_code=%x' python3 -IB -u s7_girth11.py
~~~

**[Cited: offline background for Erdős #530]** Phal and Gemini prove the strict Sidon upper coefficient $1-2^{-1{,}050{,}004}$. Bailleul and Riblet prove the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ in the supplied collection, and Park also proves that coefficient. The graph argument here builds on the swarm's split formulation. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
