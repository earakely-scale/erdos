# S7 on every graph of odd girth at least thirteen

**Theorem [proved on paper].** Let $H$ be a finite simple graph in which every odd cycle has length at least $13$. Order its edges arbitrarily, followed by its vertices in any order. Write $f(Z)$ for the first listed edge contained in $Z$, or the first listed vertex of $Z$ as a singleton if there is no such edge. Put $f(\varnothing)=\varnothing$ and $P(Z)=\{v:v\in f(Z\cup\{v\})\}$. For disjoint $I,D\subseteq V(H)$ let $R=I\cup D$. Then

$$
 \sum_{S\subseteq D}
   |P(I\cup S)\cap P(I\cup(D\setminus S))\cap R|
 \ \le\ 2\cdot 2^{|D|}.
$$

**Corollary [cited: S7graphs.md, “Rank inequality at arbitrary retentions”].** For independent vertex retentions with probabilities $\pi_v>0$ on $\bar H$, the selection marginals $p_v$ of every randomized maximum-cardinality independent-set rule satisfy $\sum_v (2-\pi_v)p_v^2/\pi_v\le2$. Vertices of retention zero may be deleted. The cited reduction first averages S7 over the two-copy patterns for each generic priority rule and then applies convexity to the marginal polytope. [Two-copy and convexity argument](S7graphs.md#rank-inequality-at-arbitrary-retentions-proved)

**[Proved]** The theorem includes graphs for which deleting any one vertex leaves an odd cycle. For example, replace the edges of $K_4$ by internally disjoint paths, of lengths $4,4,5$ on its three perfect matchings, respectively. Its four subdivided triangles have length $13$ each, and each subdivided four-cycle has even length. These account for every simple cycle. Each original vertex misses the triangle on the other three originals. Each internal vertex lies on a path used by just two of the four triangles.

## 1. A bipartite set chosen by the priority order

**[Cited: NOTES.md §§0, 2 and S7.md §8]** Restriction to $H[R]$ preserves the common pivots in $R$ and the odd-girth hypothesis, so assume $R=V(H)$. Choose $S$ uniformly, put $X=I\cup S$, $Y=I\cup(D\setminus S)$, and write $K=P(X)\cap P(Y)$. If $A$ is an independent set of $H$, every winner meets $A$ at most once. Since $K\cap X\subseteq f(X)$ and $K\cap Y\subseteq f(Y)$, there are at most two common pivots in $A$. Lemma C injects each split with two into a split with zero by swapping those two exclusive vertices between the copies. The vertex moved into a given copy is the unique $A$-vertex of its new winner. Consequently

$$
 \mathbb E|K\cap A|=1-\Pr\bigl(|K\cap A|=0
                 \text{ and the split is outside the swap image for }A\bigr).
 \tag{1}
$$

Indeed, the average is one plus the probability of two minus the probability of zero, and injectivity pairs each split with two to exactly one split in the image. Two independent classes cover a bipartite $H$, which proves that case. The earlier odd-cycle proof uses (1) after deleting one late cycle vertex. [Clique swap and inverse](NOTES.md#2-lemma-c-cliques-of-g-split-by-split-proved) · [Swap for arbitrary edge orders](S7graphs.md#splits-and-the-edge-order-bound-proved) · [Odd-cycle deficit proof, §8](S7.md)

**[Proved]** Suppose $H$ is non-bipartite. Read its edges in priority order and stop at the first edge $e_*$ for which the **induced graph on all endpoints seen so far** is non-bipartite. Such a step exists because the endpoints of the whole list contain every cycle. Let $F$ consist of the edges strictly before $e_*$, let $U=V(F)$ be their endpoints, and take the two independent classes $A,B$ of $H[U]$. Write $J=H[U\cup e_*]$. A shortest odd cycle $C$ of $J$ has length $\ell\ge13$, with at least $\ell-2\ge11$ vertices in $U$. In particular $F$ contains the first two edges $e_1,e_2$. The graph with edges $F$ may have fewer edges than the induced graph $H[U]$.

**[Proved]** An edge *separates* if its two endpoints lie exclusively in opposite copies. If an $F$-edge lies in $X$, every $f(X\cup\{v\})$ is an edge of $F$, so $P(X)\subseteq U$. The same holds for $Y$. Hence $K\setminus U$ is empty unless **every** $F$-edge separates. If $I$ meets $U$, separation is impossible, and (1) on $A,B$ finishes the proof.

**[Proved]** Now suppose $I\cap U=\varnothing$. Write $r=|U|-c$, where $c$ is the number of connected components of $(U,F)$. Each endpoint in $U$ has an independent fair assignment. There are two proper colourings per component, since $(U,F)$ is bipartite, so the probability that every $F$-edge separates is $2^{-r}$. Also $K\subseteq f(X)\cup f(Y)$, which has size at most four. It follows that

$$
 \mathbb E|K\setminus U|\le 4\,2^{-r}. \tag{2}
$$

By (1) and (2), a total unmatched-zero probability of $4\,2^{-r}$ across the two classes suffices to bound all uncovered vertices together.

## 2. Splits outside the swap image

**[Proved]** Take $u\in e_1\setminus e_2$ and let $A_u$ denote its colour class in $H[U]$. Write $N_F[u]$ for $u$ and its neighbours through edges of $F$. Put

$$
 W=N_F[u]\cup e_2,\qquad m=|W|.
$$

In particular $e_1\cup e_2\subseteq W\subseteq U$. Consider the event $E_u$ on which all of $W$ is exclusive to one copy $Z$ and the other copy $Z'$ contains at least one $F$-edge. Then $P(Z)=e_1$. In $Z'\cup\{u\}$ the winner belongs to $F$, and none of the $F$-neighbours of $u$ is present. Thus $u\notin P(Z')$. The other endpoint of $e_1$ belongs to the other colour class, so $K\cap A_u=\varnothing$.

**[Proved]** No split in $E_u$ belongs to the swap image for $A_u$. In a preimage, $u$ must have moved into $Z$, since $f(Z)=e_1$ and $u$ is its sole $A_u$-vertex. The other exchanged vertex $s$ is now exclusively in $Z'$. The old copy $(Z\setminus\{u\})\cup\{s\}$ misses $e_1$ and still contains $e_2$, because $u\notin e_2$. Its winner is therefore $e_2$, whose endpoints are now exclusively in $Z$. This contradicts the requirement that $s$ belonged to that old copy's winner.

**[Proved]** The two orientations of $W$ have total probability $2^{1-m}$. Conditional on either orientation, all vertices of $U\setminus W$ still have independent fair coins. If there is an $F$-edge disjoint from $W$, the probability that $Z'$ contains one is at least $1/4$. If there are three vertex-disjoint such edges, it is at least $1-(3/4)^3=37/64>1/2$.

## 3. Counting the edges available on the far side

**[Proved]** Distances along $C$ agree with distances in $J$. If a path between two cycle vertices were shorter than the shorter arc, joining it to either arc would give two closed walks shorter than $\ell$. Since the arc lengths have opposite parity, one walk would be odd and would contain a shorter odd cycle. On a cycle of length $\ell>3d$, a set of cycle diameter at most $d$ lies in an arc of length $d$. Indeed, number the positions relative to one member between $-d$ and $d$. If the extremes were more than $d$ apart, the arc the other way would have length at least $\ell-2d>d$ as well. Thus such a set contains at most $d+1$ vertices.

**[Proved]** The vertices at distance at most two from $u$ in $J$ meet $C$ in at most five vertices, by the diameter bound with $d=4$. The closed neighbourhood of $e_2$ meets $C$ in at most four, with $d=3$. The closed $F$-neighbourhood of $W$ lies in their union. It therefore misses at least one of the eleven or more cycle vertices in $U$. Such a vertex is incident with an $F$-edge, and that edge is disjoint from $W$. This supplies the first probability bound in §2 for every eligible $u$.

**[Proved]** The star consisting of all $F$-edges at $u$, together with $e_2$, is a forest on $W$. The edge $e_2$ avoids $u$ and cannot join two of its neighbours, since $H$ is triangle-free. Extend this forest to a spanning forest of $(U,F)$, which has $r$ edges. Each vertex of $C\cap(U\setminus W)$ needs an incident edge in the extension, since the components on $U$ have no isolated vertices. Each added edge covers at most two of these vertices.

* **[Proved] If $e_2$ meets $N_F[u]$,** the initial forest is a tree with $m-1$ edges and diameter at most three. It contains at most four cycle vertices. The extension has to cover at least $11-4=7$ further cycle vertices with at least four edges. Hence $r\ge m+3$. The single disjoint $F$-edge from the preceding argument gives

  $$
  \Pr(E_u)\ge 2^{1-m}/4=2^{-m-1}\ge4\,2^{-r}.
  $$

* **[Proved] If $e_2$ is disjoint from $N_F[u]$,** the initial forest has $m-2$ edges. Its star has diameter two and contains at most three vertices of $C$. Together with $e_2$ it contains at most five. At least $11-5=6$ more cycle vertices must be covered, so $r\ge m+1$. When $r\ge m+2$, one disjoint $F$-edge gives $\Pr(E_u)\ge2^{-m-1}\ge2\,2^{-r}$. When $r=m+1$, exactly three forest edges were added. To cover six distinct further cycle vertices, their six endpoints must be distinct and all outside $W$. The three-edge probability bound gives $\Pr(E_u)>2^{1-m}/2=2\,2^{-r}$.

**[Proved]** If $e_1,e_2$ meet, the unique endpoint $u\in e_1\setminus e_2$ has the common endpoint as an $F$-neighbour, and the first case covers all of (2). If $e_1,e_2$ are disjoint, both endpoints of $e_1$ are eligible. They belong to different colour classes, and each supplies a deficit of at least $2\,2^{-r}$ in its own instance of (1). These two expectations add even if the events overlap. In either case $\mathbb E|K\cap U|\le 2-4\,2^{-r}$. Adding (2) proves the theorem.

## 4. Scope and finite checks

**[Proved]** The length assumption supplies eleven covered cycle vertices and the inequality $\ell>3\cdot4$ in the diameter estimate. The result holds for all graph orders $n$. Graphs of order less than thirteen under this hypothesis are bipartite. For an individual pattern on a triangle-free graph, it suffices that the first non-bipartite induced graph $J$ in §1 have odd girth at least thirteen, even if $H[R]$ contains a shorter odd cycle elsewhere.

**[Cited: S7graphs.md and S7graphs10.md]** For the wider conjecture with odd girth at least seven, exact enumeration already covers all graphs of order at most ten. **[Cited: D.md §§1–4]** All single odd cycles of length at least seven have a paper proof. Graphs of odd girth $7,9,11$ outside the previously covered cases still require further arguments. [Through nine vertices](S7graphs.md) · [Ten vertices](S7graphs10.md) · [Alternating-set proof for cycles](D.md)

**[Proved and checked by computation]** At length $11$ the two events in §2 can be too small to cover the allowance in (2). On $C_{11}$, take $I=\varnothing$ and start the list with $01,34,12,56,78,\{9,10\}$, writing $ij$ for the edge $\{i,j\}$. The first five edges form $F$ with $r=5$. For $u=0,1$ the respective forced sets have sizes four and five. For either choice the edges $56,78$ are exactly the two disjoint edges available in the other copy. Their probability of contributing at least one edge is $7/16$. Thus $\Pr(E_0)+\Pr(E_1)=7/128+7/256=21/256$, whereas (2) allows $4/32=32/256$. This example locates the loss in the estimate even on a cycle where S7 is known. [Exact prefix counts](logs/s7_beyond.log)

**[Computation]** The standard-library checker uses the accepted winner and forced-pivot routines. Each of five graphs on 14–17 vertices receives 100 seeded random edge and vertex orders plus one prescribed edge order. For each order it takes 200 distinct uniformly sampled intersections, then adds the empty set, the whole vertex set, and the complement of the prefix support. It enumerates every split of every selected intersection. It checks the induced bipartition, shortest-cycle distances, forest bounds, remote edges, separation probability, both swaps and their inverse, the unmatched events with their claimed probabilities, and the final sum. The prescribed order on the thirteen-cycle fixtures realizes $r=m+1$, where the proof needs three disjoint edges. A five-cycle control has sum $68$ on $32$ splits, giving $17/8$. [Exact checker](s7_beyond.py) · [Seed and counts](logs/s7_beyond.log)

**[Computation]** On the 24-vertex subdivision of $K_4$ above, the checker enumerates its four odd cycles and verifies that their common intersection is empty. It chooses a priority order for each of the four that makes that cycle appear at the stopping step. A direct scan of the ordered structures verifies the same split estimates on all 26,624 splits of twelve prescribed patterns. [Subdivision check](s7_beyond.py) · [Exact counts](logs/s7_beyond.log)

The checker runs with `python3 -IB s7_beyond.py` from this directory. The archived command also records the process exit code.

~~~sh
/usr/bin/time -f 'exit_code=%x' python3 -IB s7_beyond.py
~~~

**[Cited: offline sources for Erdős #530]** The Sidon-set bounds motivating this graph question include the upper coefficient $1-2^{-1{,}050{,}004}$ of Phal–Gemini and the lower coefficient $1/(3\sqrt3)$ of Bailleul–Riblet. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ in the supplied collection. Park also proves that coefficient. The literature check used the supplied offline papers. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
