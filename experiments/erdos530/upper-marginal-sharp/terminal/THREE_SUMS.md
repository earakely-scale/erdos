# Three sums

Part of PRIORITY t-b90d515265 (task t-3a50663cb9). This note proves the conjecture THREE_SUMS. It sits beside [SINGLE_PAIR.md](SINGLE_PAIR.md) (one sum, one difference), [TWO_LENGTHS.md](TWO_LENGTHS.md) (two differences) and TWO_SUMS (two sums, one difference; task t-cffb370bd6, in review when this was written). [Checker](three_sums_check.py) · [Log](three_sums_check.log)

**Theorem [paper proof].** Let $U\subset\mathbb Z$ be finite and let $s_1,s_2,s_3$ be distinct integers. Every graph $G$ on $U$ whose edges are pairs $\{u,v\}$ with $u+v\in\{s_1,s_2,s_3\}$ is h-perfect. Any subset of the allowed pairs may be retained.

$\operatorname{STAB}(G)$, $H(G)$ and h-perfection are as in TWO_LENGTHS.md. $H(G)$ is the set of $x\ge0$ with $x(Q)\le1$ for every clique and $x(C)\le(|C|-1)/2$ for every induced odd cycle of length at least five.

**Summary of the route.** The three reflections generate the wallpaper group $p2$. Its Cayley graph on the three reflections is the honeycomb, which is bipartite. Each orbit of the graph is the honeycomb modulo a translation, possibly together with half-turns. Every half-turn of the honeycomb swaps its two colour classes. So an orbit with no half-turns is bipartite. An orbit with half-turns embeds in the plane minus two cone points, both odd, and the parity of a closed walk is the sum of its winding numbers about them. The Jordan curve theorem bounds these winding numbers on simple cycles, and Lemma A (appendix) turns that bound into h-perfection. This is the task's suggested route. Its "translations commute" relation is what makes the lift the honeycomb, a planar graph, rather than a tree.

## 1. Coordinates and orbits [paper proof]

Put $h(v)=2v-s_1$ and $\delta_i=s_i-s_1$, so $\delta_1=0$ and $\delta_2,\delta_3$ are distinct and nonzero. An edge with sum $s_i$ joins $u,v$ with $h(u)+h(v)=2\delta_i$, i.e. $h(v)=r_i(h(u))$ for the reflection $r_i(h)=2\delta_i-h$.

Let $P=\mathbb Z^2\rtimes\{\pm1\}$, with elements $(A,\varepsilon)$ and product $(A,\varepsilon)(B,\eta)=(A+\varepsilon B,\varepsilon\eta)$. Let $\ell(a_1,a_2)=2\delta_2a_1+2\delta_3a_2$. Then

$$\varphi(A,\varepsilon):\ h\mapsto\varepsilon h+\ell(A)$$

is a homomorphism from $P$ to the affine maps of $\mathbb Z$. With $C_1=(0,0)$, $C_2=(1,0)$, $C_3=(0,1)$ and $\rho_i=(C_i,-1)$, we have $\varphi(\rho_i)=r_i$.

Let $g=\gcd(\delta_2,\delta_3)$. The group $\varphi(P)$ consists of the maps $h\mapsto\pm h+2gn$. So every edge joins two values in one *orbit* $O=(h_0+2g\mathbb Z)\cup(-h_0+2g\mathbb Z)$. Call $O$ **self-paired** when these two classes coincide, i.e. when $g\mid h_0$. $G$ is the disjoint union of its induced subgraphs $G_O$ on $\{v\in U:h(v)\in O\}$. A disjoint union of h-perfect graphs is h-perfect (sample independent stable sets). So fix one orbit $O$ and a representative $h_0$.

## 2. The honeycomb lift [paper proof]

Let $X$ be the graph on $P$ with edges $\{p,\rho_ip\}$ for $i=1,2,3$. Since $\rho_i(A,\varepsilon)=(C_i-A,-\varepsilon)$, the vertex $(A,+1)$ is adjacent exactly to $(C_i-A,-1)$, $i=1,2,3$. Place $(A,+1)$ at the point $A$ and $(B,-1)$ at $c-B$, where $c=(\tfrac13,\tfrac13)$. The neighbours of $A$ then sit at $A+(c-C_i)$. The three vectors $c-C_i$ sum to zero, and any two of them span $\mathbb R^2$. After a linear change of coordinates this is the regular honeycomb with straight edges. $X$ is a plane graph whose faces are hexagons, and it is **bipartite** with sides $\varepsilon=\pm1$.

**(a) Values.** Define $\lambda(p)=\varphi(p)(h_0)$. Then $\lambda(\rho_ip)=r_i(\lambda(p))$, and $\lambda$ maps $P$ onto $O$.

**(b) Fibres.** $\lambda(p)=\lambda(p')$ if and only if $p^{-1}p'\in\Gamma$, the stabiliser of $h_0$ under $\varphi$. So the fibres are the orbits of the right action $p\mapsto p\gamma$ of $\Gamma$. Right multiplication commutes with the left multiplication by $\rho_i$, so it is an automorphism of $X$. In the plane picture:

- $\gamma=(V,+1)$ is the translation by $V$: $A\mapsto A+V$ and $c-B\mapsto c-B+V$;
- $\gamma=(V,-1)$ is the half-turn $x\mapsto(c-V)-x$ about $(c-V)/2$, since $(A,+1)\mapsto(A+V,-1)$ at $c-A-V$ and $(B,-1)\mapsto(B-V,+1)$ at $B-V$.

$\Gamma$ consists of:

- the translations by $nT$, where $T=(\delta_3/g,-\delta_2/g)$ spans $\ker\ell$ (rank 1, since $\ell\ne0$);
- in the self-paired case only, the half-turns $(A,-1)$ with $\ell(A)=2h_0$. That equation is solvable iff $g\mid h_0$, and then $A\in A_0+\mathbb ZT$. Their centres are $c_0+\tfrac t2T$ for every $t\in\mathbb Z$, where $c_0=(c-A_0)/2$.

**(c) Parity.** For $\gamma\in\Gamma$, the parity of the distance from $p$ to $p\gamma$ in $X$ is $\pi(\gamma)=0$ for a translation and $\pi(\gamma)=1$ for a half-turn, because $(A,\varepsilon)\gamma$ has sign $\varepsilon\eta$. **Every half-turn is odd** and every translation is even. This is the one place where the argument differs from TWO_SUMS, where the parity of $T$ and of each half-turn depended on the parameters.

**(d) Half-turn centres.** A half-turn fixes no vertex, since it changes $\varepsilon$. So its centre is either a hexagon centre or the midpoint of an edge $\{p,\rho_ip\}$ that it reverses. In the second case $\lambda(\rho_ip)=\lambda(p)$, so $r_ih=h$ for $h=\lambda(p)$, i.e. $h=\delta_i$ and $v=s_i/2$. Call such an edge of $X$ a **loop segment**. It represents no edge of $G$, since $\{v,v\}$ is not a pair.

**(e) Edges.** For an edge $uv$ of $G_O$ with $u+v=s_i$, every lift $p$ of $u$ has exactly one $X$-neighbour $\rho_ip$ in direction $i$, and $\lambda(\rho_ip)=h(v)$. The sums are distinct, so $i$ is determined by $uv$. These edges of $X$ form one $\Gamma$-orbit $\mathcal E(uv)$, and none of them is a loop segment.

## 3. Embedding [paper proof]

This is TWO_SUMS §3 word for word, with the honeycomb in place of the square grid. Fix an $\mathbb R$-linear $\zeta_0:\mathbb R^2\to\mathbb C$ with $\zeta_0(T)=1$.

- **Cylinder case** ($O$ not self-paired): $\Phi=e^{2\pi i\zeta_0}$, $P_*=\{0\}$.
- **Cone case** ($O$ self-paired): $\Phi=\cos(2\pi\zeta)$ with $\zeta(z)=\zeta_0(z-c_0)$, $P_*=\{1,-1\}$. The half-turn about $c_0+\tfrac t2T$ acts as $\zeta\mapsto t-\zeta$, and the translation by $nT$ as $\zeta\mapsto\zeta+n$.

In both cases $\Phi(z)=\Phi(z')$ iff $z'\in\Gamma z$, as maps of the plane. Map each vertex of $G_O$ to $\Phi$ of a lift, and each edge $uv$ to $\Phi(e)$ for $e\in\mathcal E(uv)$. This is an embedding of $G_O$ in $\mathbb C\setminus P_*$, by the same four checks:

1. Vertex fibres are $\Gamma$-orbits.
2. $\Phi(e)$ is an arc. Otherwise some $\gamma\ne1$ maps $e$ onto itself or identifies its ends, which makes $e$ a loop segment.
3. Distinct edges have disjoint interiors, because $\mathcal E(uv)$ is one orbit.
4. Vertices map to vertices, and $\Phi^{-1}(P_*)$ consists of half-turn centres (cone case only). A hexagon centre lies on no edge, and a loop segment's midpoint lies on no other edge.

## 4. Parity [paper proof]

Let $W$ be a closed walk of length $\ell$ in $G_O$. Lift it edge by edge from a lift $p_0$ of its start. It ends at $p_0\gamma_W$ with $\gamma_W\in\Gamma$, and since $X$ is bipartite, $\ell\equiv\pi(\gamma_W)\pmod2$.

**Cylinder case.** $\gamma_W$ is a translation, so $\ell$ is even. **$G_O$ is bipartite**, hence h-perfect.

**Lean status.** The cylinder case, for any number of sums, is Lean-checked in `ErdosSwarm/Erdos530SumClasses.lean` (`colorable_two_of_sums`, `hPerfect_iff_induce_sums`); the cone case, and with it the Theorem, is Lean-checked in `ErdosSwarm/Erdos530ThreeSums.lean` (`hPerfect_of_three_sums`), by a route that replaces the plane embedding of §3 and the Jordan curve theorem with an integer face function. The consequences for #530 (last section before the appendix) stay on paper.

**Cone case.** Let $w_{\pm1}(W)$ be the winding numbers of $\Phi\circ(\text{lift})$ about $\pm1$. The computation is that of TWO_SUMS §4. Along the lifted path, $\Phi-1=-2\sin^2(\pi\zeta)$ and $\Phi+1=2\cos^2(\pi\zeta)$, and neither factor vanishes. So $w_1=\Delta\arg\sin(\pi\zeta)/\pi$ and $w_{-1}=\Delta\arg\cos(\pi\zeta)/\pi$. Let $\gamma_W$ act as $\zeta\mapsto\sigma\zeta+n$. By $\sin\pi(\zeta+n)=(-1)^n\sin\pi\zeta$, $\sin\pi(n-\zeta)=(-1)^{n+1}\sin\pi\zeta$ and $\cos\pi(\pm\zeta+n)=(-1)^n\cos\pi\zeta$, we get $w_{-1}\equiv n$, and $w_1\equiv n$ for a translation, $w_1\equiv n+1$ for a half-turn. Here every translation is even and every half-turn is odd, so

$$\ell\ \equiv\ w_1(W)+w_{-1}(W)\pmod 2. \tag{P}$$

Check: a translation gives $2n\equiv0$, and a half-turn gives $2n+1\equiv1$. In the notation of TWO_SUMS (P), $\pi_+=\pi_-=1$: **both cone points are odd**. For example, a triangle $a+b=s_1$, $b+c=s_2$, $a+c=s_3$ winds once around one of them.

## 5. Proof of the theorem [paper proof]

In the cone case put $L(W)=w_1(W)-w_{-1}(W)$. $L$ is additive on the cycle space, and by (P), $L(W)\equiv\ell$ for every closed walk. A simple cycle $C$ of length at least 3 maps to a simple closed curve (§3). By the Jordan curve theorem, $w_{\pm1}(C)\in\{0,\varepsilon\}$ for one orientation sign $\varepsilon$, so $|L(C)|\le1$. Lemma A (appendix) applies, so $G_O$ is h-perfect. The cylinder case was settled in §4. Hence every $G_O$, and so $G$, is h-perfect. $\square$

**Remarks.**

- *Structure.* $G$ has maximum degree at most 3 (one neighbour per sum) and no $K_4$, as the task notes. The full support graph on a window is a plane graph with at most two odd faces, around the two cone points (not used in the proof).
- *Fewer sums.* Edge sets using only two of the sums are covered (take any third sum). With one sum, $G$ is a matching.
- *Sharpness in the number of sums [exact computation].* Four sums realize 11 of the 26 minimal non-h-perfect graphs on at most 8 vertices (§6, part 1). For example, M1 is realized with sites $(6,5,2,3,1,4)$ and sums $9,7,5,6$, and it is not h-perfect (§6, part 2). (Informally, the proof fails there because four reflections generate a translation group of rank up to 3, so the lift is no longer planar.)

## 6. Exact computation

[Checker](three_sums_check.py), stdlib Python with exact integer and `Fraction` arithmetic. It imports the accepted `realize.py` (`Mode`, `search`, `witness`), `search/graphs.py` (canonical forms, clique-cutset atoms), `exact7/verify_facets.py` (exact cube clipping) and `terminal-census/census.py` (cliques, holes, `check_point`). None of them is modified. It refuses to run under `python3 -O`.

**Parameters.** On the window $\{0,\ldots,N-1\}$, every triple $s_1<s_2<s_3$ in $[1,2N-3]$ (the sums of two distinct sites) is used, up to the reflection $v\mapsto N-1-v$. Other sums give no edges. Graphs on any $N$ consecutive integers, or on fewer sites, are covered by translation and isolated vertices.

1. **Probe [exact computation].** For each of the 26 minimal graphs M1–M26 read from realize.log, `realize.search` runs exhaustively in Mode(3,0), Mode(4,0) and Mode(3,1). It finds 0, 11 and 22 realizable graphs, matching the probe in the task and its correction (msg 51039). Four sums realize M1, M2, M4, M7, M9, M11, M12, M15, M16, M17 and M21. Three sums plus one difference miss M3, M5, M14 and M26. The log has the full 26 × 3 table.
2. **Sharpness control [exact computation].** `realize.witness` gives the four-sum realization of M1 above. `census.check_point` verifies exactly that realize.log's certificate $x=(2/3,1/3,\ldots,1/3)$ satisfies every clique and odd-hole row, and that $w\cdot x=7>\alpha_w=6$ for $w=(3,\ldots,3)$. So M1 is not h-perfect.
3. **Honeycomb holonomy [exact computation].** For every full support graph, the checker lifts each vertex to $P$ with exact integer $\lambda$, and each edge by $\rho_i$, asserting $\lambda(\rho_ip)=h(v)$. Every simple cycle is then lifted. The checker asserts that the holonomy $\gamma$ stabilises $h_0$, that the cycle is odd exactly when $\gamma$ is a half-turn, and that a translation holonomy is $0$ or $\pm T$. Windows $N=10,20,30$ have 318, 12,059 and 226,206 simple cycles in their full support graphs, so every simple cycle of every edge subset on those windows is checked. Every holonomy is the identity, $\pm T$ or a half-turn. Every odd cycle has half-turn holonomy and every even cycle has translation holonomy, as (P) requires. The log gives the counts by type.
4. **Every edge subset [exact computation].** The support graphs are closed under single-edge deletion and deduplicated by canonical form, with isolated vertices removed. Each subgraph is split into clique-cutset atoms. Each atom class is certified by clipping the unit cube with its maximal-clique and induced odd-hole rows, and comparing the vertices with the stable-set indicators (`verify_graph` asserts equality).

   | $N$ | sum triples | support graphs (iso.) | edge subsets (iso.) | atom classes | stable-set vectors recovered |
   | ---: | ---: | ---: | ---: | ---: | ---: |
   | 9 | 231 | 111 | 472 | 14 (largest order 9) | 485 |
   | 10 | 344 | 160 | 1,136 | 27 (largest order 10) | 1,778 |
   | 11 | 489 | 239 | 2,624 | 43 (largest order 11) | 4,377 |
   | 12 | 670 | 328 | 6,562 | 80 (largest order 12) | 13,746 |

   Every edge subset of every three-sum support on 12 or fewer consecutive integers is h-perfect. This extends the $n\le8$ consequence of the probe to $N\le12$.

5. **Full support graphs on larger windows [exact computation].** Each full support graph, up to isomorphism, is split into atoms, and each atom is clipped. This covers every induced subgraph, i.e. every site subset of the window with all three sums' pairs retained. On $N=13$ there are 444 support classes and 30 atom classes (largest order 13), with 4,754 vectors. All are h-perfect.

Runtime and peak memory: one run of the default command took 9 min 10 s wall time on a shared 4-core machine (load about 9), with a peak of 24 MB resident. Parts 1–3 take under a minute, the $N=12$ subsets about 4 min and the $N=13$ full supports about 4 min. A second run, made in parallel, was byte-identical. Reproduce from this directory with from this directory with

~~~sh
python3 -IB three_sums_check.py > /tmp/erdos530-three-sums.log
cmp three_sums_check.log /tmp/erdos530-three-sums.log
~~~

## Consequence for Erdős #530

Labels are as in SINGLE_PAIR.md (T5). An edge witnessed by a recorded pair $a<b$ satisfies $x+y=a+b$ or $|x-y|=b-a$. So $k$ recorded pairs give at most the labels $\{s_1,\ldots,s_k,d_1,\ldots,d_k\}$.

**Corollary [paper proof].** A graph whose edges are labelled from a set $\Lambda$ of sums and differences is h-perfect whenever $\Lambda$ lies inside one of the following:

| label set | source | status |
| --- | --- | --- |
| $\{s,d\}$ | SINGLE_PAIR.md | accepted |
| $\{d_1,d_2\}$ | TWO_LENGTHS.md | accepted |
| $\{s_1,s_2,s_3\}$ | this note | paper proof |
| $\{s_1,s_2,d\}$ | TWO_SUMS (t-cffb370bd6) | in review when written; drop this row if it is not accepted |

**Lean status.** The classification by numbers of sums and differences (h-perfection is forced exactly by at most three sums, two sums and one difference, or two differences) is Lean-checked in `ErdosSwarm/Erdos530LabelClassification.lean` (`forcesHPerfect_iff`); which label sets occur on terminal graphs stays open.

For three recorded pairs, then, a non-h-perfect atom (with clique gluing, atom by atom) needs a labelling in which every choice of labels uses one of the following:

- **two differences and a sum:** $\{s,d_1,d_2\}$ realizes 22 of the 26 minimal graphs (REALIZE.md, family (b) with one sum);
- **three differences:** $\{d_1,d_2,d_3\}$ realizes 24 of the 26 (REALIZE.md, family (a));
- **three sums and a difference:** $\{s_1,s_2,s_3,d\}$ realizes 22 of the 26 (§6, part 1).

Four or more sums need four recorded pairs. Four sums alone already realize 11 of the 26 (§6, part 1), so THREE_SUMS is sharp in the number of sums.

Lean: [Erdos530LabelSharp](../../../../ErdosSwarm/Erdos530LabelSharp.lean) checks that the four minimal label sets (four sums; three sums and a difference; one sum and two differences; three differences) do not force h-perfection, by one graph (M1); the counts out of 26 stay exact computation.

**Open.** These are the label sets that can carry an obstruction, as computed here. Which of them actually occur on reachable terminal atoms, and how often, is open. So is everything about atoms with heavy edges, and anything about four or more recorded pairs beyond the realizability counts above.

## Appendix: Lemma A [paper proof]

Lean: [Erdos530ParityFunctional](../../../../ErdosSwarm/Erdos530ParityFunctional.lean) checks Lemma A (`hPerfect_of_parity_functional`). For the Theorem itself see the Lean status note in §4.

This is TWO_SUMS.md §6 (t-cffb370bd6, in review), restated so that this note stands alone. Once TWO_SUMS is accepted, cite it instead.

**Lemma A.** Let $G$ be a finite simple graph, and let $L$ be a homomorphism from its integer cycle space to $\mathbb Z$ such that (1) $L(C)\equiv|C|\pmod2$ for every closed walk and (2) $|L(C)|\le1$ for every simple cycle. Then $G$ is h-perfect.

*Proof.*

1. **Edge potentials.** Fix a spanning forest $F$. Put $k(e)=L(C_e)$ for each oriented non-forest edge, where $C_e$ is its fundamental cycle, and $k=0$ on forest edges. Then $\sum_Ck=L(C)$ for every closed walk.
2. **Odd offsets.** Properly 2-colour each tree of $F$ by $c$. Then $n_{uv}=c_v-c_u-k_{uv}$ is odd on every edge, by (1), and $\sum_Cn=-L(C)$.
3. **Potential.** Let $x\in H(G)$ and $s_{uv}=1-x_u-x_v\ge0$. By TWO_LENGTHS step 4, every odd cycle has $\sum s\ge1$. So the constraints $\varphi_v-\varphi_u\le n_{uv}+s_{uv}$ have no negative cycle: a simple cycle has weight $-L(C)+\sum s\ge0$, by (2) and parity, and a 2-cycle has weight $2s_{uv}\ge0$. Hence there is $\varphi$ with $|\varphi_v-\varphi_u-n_{uv}|\le s_{uv}$.
4. **Rounding.** Give $v$ the arc of length $x_v$ centred at $\varphi_v/2\in\mathbb R/\mathbb Z$. Adjacent arcs have disjoint interiors, because $n_{uv}$ is odd. A uniform point of the circle picks a stable set containing each $v$ with probability $x_v$. So $x\in\operatorname{STAB}(G)$. $\square$
