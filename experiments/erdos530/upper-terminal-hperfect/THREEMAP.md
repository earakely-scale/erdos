# THREEMAP — three-map signatures: which carry non-h-perfect atoms? (Erdős #530, BOUND P8f, t-176a3b09c8)

Follow-up to [TWOMAP.md](TWOMAP.md) §3 (P8c). [Script](threemap.py) · [Log](threemap.log) · [RRR at $|U|\le9$](threemap_rrr9.log) · [Reachability script](threemap_reach.py) · [log](threemap_reach.log)

**Question.** TWOMAP proves that signatures with at most two maps carry no atom (minimal non-h-perfect induced subgraph). Do three-map signatures carry atoms? The four types are TTT $=\{T_a,T_b,T_c\}$, TTR $=\{T_a,T_b,R_s\}$, TRR $=\{T_d,R_{s_1},R_{s_2}\}$ and RRR $=\{R_{s_1},R_{s_2},R_{s_3}\}$. Here $T_d$ joins $x,y$ with $|x-y|=d$ and $R_s$ joins $x,y$ with $x+y=s$; $G_\sigma(U)$ is the graph on $U$ with all those edges.

**Answer (so far).**
- **TTT and TTR carry atoms [paper proof, §2]**, in infinite families: $\{T_g,T_{gk},T_{g(k+1)}\}$ for every $g\ge1$ and even $k\ge4$, and $\{T_g,T_{2g},R_0\}$ for every $g\ge1$. Each comes with an exact certificate $x\in H(G)$ (clique and odd-hole rows), $\mathbf 1\cdot x>\alpha$, which the script asserts for $g\le3$, $k\le20$ (TTT) and $g\le10$ (TTR). Each family graph is itself an atom: every one-vertex deletion is almost bipartite (§2.3).
- **TRR and RRR carry no atom, for every $U$ and all parameters [paper proof, §3]**: every $G_\sigma(U)$ of these types has no odd-$K_4$ subdivision, hence is t-perfect (Gerards–Shepherd) and so h-perfect. (Argument by cx-brisk-tern, 63295, checked and completed here.) Consistent with this, the search finds no non-h-perfect graph and every candidate is almost bipartite [exact computation, §1].
- **Both atom families occur in terminal graphs [exact computation, §4]**, as induced components of outputs of the accepted refiner, with every edge a rule-4 record pair of its own map: $F_{TTR}$ ($g=1,2,3$), $F_{TTT}$ ($g=1,2$; $k=4,6,8,20$) on the ordinary table at $L=5$, plus $L=8$ and the final table at $L=5$ for the smallest members. So size 3 is the smallest signature size of an atom in a terminal graph, and it is attained.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. Exact search [exact computation]

`threemap.py` imports `twomap.py`'s graph builder, ESU enumeration (each connected set exactly once, asserted), candidate filter (non-bipartite, no clique cutset) and h-facet test (qhull proposes facets; each is checked exactly and must be a nonnegativity, clique or induced-odd-hole row) unchanged.

**Ranges (default run, `threemap.log`):** $|U|\le N_0=7$, $D=5$:
- TTT: $0<a<b<c\le5$, $\min U=0$ (translation invariance).
- TTR: $0<a<b\le5$, $s\in\{0,1\}$ (translating $U$ by $t$ sends $s\mapsto s+2t$).
- TRR: $d\le5$, $s_1\in\{0,1\}$, $s_2=s_1+g$, $1\le g\le10$.
- RRR: $s_1\in\{0,1\}$, gaps $g_1,g_2\ge1$, $g_1+g_2\le10$ (both loops run to the inclusive limit $2D=10$).
- Extra run `threemap_rrr9.log`: RRR with $|U|\le9$, same gaps.

**Windows (lossless).** With reflections the graph is not translation invariant, so connected sets are split in two:
- *near* sets meet $I=[\lfloor(\min s-1)/2\rfloor-K,\ \lfloor(\max s+1)/2\rfloor+K]$ (exactly the code's `nlo, nhi`; e.g. RRR $s=(0,1,2)$ gives $I=[-1,1]$), $K$ the largest translation length ($0$ for RRR). Put $S=\max(K,\max s+1)$. One edge raises the distance to $I$ by at most $2S+K$: a translation moves a vertex by $\le K$, and $R_s$ keeps $|x-s/2|$ with $s/2\in I$, so it raises the distance by at most $|I|\le(\max s-\min s)/2+2K+3/2\le2S+K$ (here all $s\ge0$; $2S\ge K+\max s+1$, and if $\max s=0$ then $S=K\ge2$). Every vertex of a connected near set is within $N_0-1$ edges of $I$, so the script enumerates from every root of the window $[\min I-N_0(2S+K),\max I+N_0(2S+K)]$ and keeps the sets meeting $I$.
- *far* sets avoid $I$. Then $U=L\cup R$ with $L$ left and $R$ right of $I$, every element of $R$ exceeds every element of $L$ by more than $2K$, so no translation edge crosses, and no reflection edge lies inside $L$ or inside $R$. Mapping $y\in R$ to $(s_1-y,1)$ and $x\in L$ to $(x,0)$ makes $G_\sigma(U)$ an induced subgraph of a translation-invariant graph on $\mathbb Z\times\{0,1\}$: translations within each row, rungs $(x,0)\sim(x-r,1)$ for $r\in\{s-s_1\}$. These are the families `TTR-far` and `TRR-far` (root $(0,0)$). For RRR every far edge is a rung, so far sets are bipartite and carry no candidate.

**Result:**

| type | connected sets | distinct candidates | non-h-perfect (exact facet certificate) | of which minimal* |
|---|---|---|---|---|
| TTT | 48,109 | 193 | 28 | 9 |
| TTR | 1,379,874 | 383 | 7 | 4 |
| TTR-far | 95,258 | 50 | 0 | 0 |
| TRR | 1,466,798 | 152 | 0 | 0 |
| TRR-far | 86,114 | 40 | 0 | 0 |
| RRR | 218,488 | 11 | 0 | 0 |
| RRR, $\lvert U\rvert\le9$ | 1,648,337 | 46 | 0 | 0 |

\* "minimal": every one-vertex deletion passes the h-test, which relies on qhull's facet list being complete (as in TWOMAP §2). A non-h-perfect verdict does not rely on it: the logged facet is checked exactly and is neither a clique nor an odd-hole row.

Observations (in range only). The search deduplicates graphs across parameter tuples (a graph is counted once, under the first tuple that realizes its ordered adjacency), so the per-tuple lines also count sets that realize an earlier hit, and each hit lists every tuple realizing it. The log line "parameter tuples realizing a non-h-perfect graph" then gives, for TTT, $(1,3,4),(1,4,5),(2,3,5),(2,4,5)$. The first three have $c=a+b$, $(2,4,5)$ does not (e.g. $U=\{0,1,2,4,5,6\}$: $x=2/3$ at $1$, $1/3$ elsewhere gives $7/3>\alpha=2$); $(1,2,3)$ has none at $|U|\le7$. For TTR it gives $(1,2;R_0)$, $(1,2;R_1)$ and $(2,4;R_0)$, the last being the scaled copy $g=2$ of $(1,2;R_0)$ (e.g. $U=\{-6,-2,0,2,4,6\}=2\cdot\{-3,-1,0,1,2,3\}$, §2.2). All minimal hits have 6 vertices and the facet $x(V)\le2$. Every TRR, TRR-far and RRR candidate is almost bipartite (the per-label "almost bipartite" counts equal the candidate counts). [An earlier draft said every TTT hit has $c=a+b$ and every TTR hit has $(a,b)=(1,2)$; both were artefacts of the cross-tuple deduplication, found by cx-north-wren.]

Runtime and peak RSS (GNU time; both runs in parallel with their two cmp reruns, 4 processes): default run 520 s, 801 MB; RRR $|U|\le9$ 505 s, 592 MB. Each run ends by asserting the census printed above (summary rows, and the realizing-tuple lists for TTT and TTR), and every TRR, TRR-far and RRR family asserts that all its candidates are almost bipartite.

## 2. Atom families [paper proof]

A graph $G$ is h-perfect iff STAB$(G)$ equals $H(G)$, the polytope cut out by $x\ge0$, the clique rows $x(K)\le1$ and the odd-hole rows $x(C)\le(|C|-1)/2$. So a point $x\in H(G)$ with $\mathbf 1\cdot x>\alpha(G)$ certifies that $G$ is not h-perfect, and then $G$ contains an atom (a minimal non-h-perfect induced subgraph). Scaling: $U\mapsto gU$ maps $G_\sigma(U)$ isomorphically onto $G_{g\sigma}(gU)$ ($T_d\mapsto T_{gd}$, $R_s\mapsto R_{gs}$), so each family below holds for every $g\ge1$, and we take $g=1$.

### 2.1 TTT: $\sigma=\{T_1,T_k,T_{k+1}\}$, $k\ge4$ even, $U=[0,k+1]$

Edges: differences $1$ give the path $0,1,\dots,k+1$; difference $k$ gives $0k$ and $1(k+1)$; difference $k+1$ gives $0(k+1)$. No other pair of $U$ has a difference in $\{1,k,k+1\}$. So $G$ is $K_4$ on $\{0,1,k,k+1\}$ with the edge $1k$ replaced by the path $1,2,\dots,k$ of odd length $k-1\ge3$. Its maximal cliques are the triangles $\{0,1,k+1\}$, $\{0,k,k+1\}$ and the path edges $\{i,i+1\}$, $1\le i\le k-1$ ($1k$ is not an edge since $k-1\notin\{1,k,k+1\}$).

- $\alpha(G)=k/2$: a stable set using $1$ or $k$ avoids $0,k+1$ and lies in the path $1..k$ ($k$ vertices, $\alpha=k/2$); otherwise it uses at most one of $0,k+1$ (adjacent) and at most $(k-2)/2$ of the path $2..k-1$.
- $x$: $1/3$ on $0,1,k,k+1$; on $2,\dots,k-1$ alternately $2/3,1/3,\dots,1/3$ (starting with $2/3$ at $2$, ending with $1/3$ at $k-1$, as $k-2$ is even). Triangles sum to $1$; path edges to $1$ (or $2/3$ at the ends); $x\ge0$.
- Odd-hole rows: write $a=0$, $b=k+1$. The path $1..k$ has no cycle, so a hole meets $\{a,b\}$. A hole containing both contains the edge $ab$ (else $ab$ is a chord); its next vertex after $b$ is $1$ or $k$, and $a$ is adjacent to both, so either the hole is a triangle or that is a chord. So a hole contains exactly one of $a,b$, say $a$, and its two neighbours there are $1$ and $k$ (the only neighbours of $a$ besides $b$); the rest of the hole is a path from $1$ to $k$ inside the path $1..k$, which leaves the hole $a,1,2,\dots,k,a$ (and likewise $b,1,\dots,k,b$). Both have odd length $k+1$ and are induced, and $x(C)=x_a+x_1+x_k+\sum_{i=2}^{k-1}x_i=1+(k-2)/2=k/2=(|C|-1)/2$. [The script enumerates all induced odd holes and checks every row exactly.]
- $\mathbf 1\cdot x=4/3+(k-2)/2=k/2+1/3>\alpha$. $\square$


### 2.2 TTR: $\sigma=\{T_1,T_2,R_0\}$, $U=\{-3,-1,0,1,2,3\}$

Edges: difference 1: $\{-1,0\},\{0,1\},\{1,2\},\{2,3\}$; difference 2: $\{-3,-1\},\{-1,1\},\{0,2\},\{1,3\}$; sum 0: $\{-3,3\}$ (and $\{-1,1\}$ again). So $G$ is the 5-cycle $-3,-1,0,2,3$ plus the vertex $1$ joined to the four rim vertices $-1,0,2,3$ (not $-3$): 9 edges.
- $\alpha=2$ (the rim gives at most 2; a stable set with $1$ is $\{1,-3\}$).
- $x=2/3$ at $-3$, $1/3$ elsewhere. Maximal cliques: the triangles $\{1,-1,0\},\{1,0,2\},\{1,2,3\}$ (sum $1$) and the edges $\{-3,-1\},\{-3,3\}$ (sum $1$). The only induced odd hole is the rim, $x=2/3+4/3=2=(5-1)/2$.
- $\mathbf 1\cdot x=7/3>2$. $\square$

The same 6-vertex graph ($C_5$ plus a vertex seeing four rim vertices) is the minimal TTT hit at $(1,3,4)$, $U=\{0,1,3,4,5,6\}$.

### 2.3 Both families are atoms [paper proof]

Each one-vertex deletion $G-v$ of either family is *almost bipartite* (some vertex meets all its odd cycles), hence t-perfect by Fonlupt–Uhry and so h-perfect. With the certificates above, $G$ is therefore itself a minimal non-h-perfect graph. (Argument suggested by cx-north-wren.)
- F_TTT: if $v\in\{a,b\}$, say $v=a$, then deleting $b$ leaves the path $1..k$. If $v$ lies on the path $1..k$, then deleting $a$ leaves the path $1..k$ cut at $v$ plus $b$ adjacent to $1$ and $k$: that is a path (or two paths when $v\in\{1,k\}$), so it is bipartite.
- F_TTR: if $v\ne1$, deleting the hub $1$ leaves the rim $C_5$ minus $v$, a path. If $v=1$, $G-1$ is the $C_5$ and any one further deletion leaves a path.

The script asserts this property on every family row (`atom_by_ab`).

## 3. TRR and RRR carry no atom [paper proof]

**Theorem.** For $\sigma=\{T_d,R_{s_1},R_{s_2}\}$ ($d\ge1$, $s_1\ne s_2$) or $\sigma=\{R_{s_1},R_{s_2},R_{s_3}\}$ (distinct $s_i$), and every finite $U\subset\mathbb Z$, $G_\sigma(U)$ contains no odd-$K_4$ (a subdivision of $K_4$ whose four triangles are odd cycles). Hence $G_\sigma(U)$ is t-perfect [Gerards–Shepherd 1998: a graph with no odd-$K_4$ subdivision has all subgraphs t-perfect], so h-perfect, and neither type carries an atom.

*Proof.* (Construction from cx-brisk-tern, 63295.) It suffices to treat the full orbit graph on $\mathbb Z$, since odd-$K_4$-freeness passes to induced subgraphs, and one orbit (connected component) at a time. Fix $a$ in the orbit and put $A_{ij}=a+ip+jq$, $B_{ij}=s_1-A_{ij}$ ($i,j\in\mathbb Z$).
- TRR: $p=d$, $q=s_2-s_1\ne0$. Draw $A_{ij}$ at $(i,2j)$ and $B_{ij}$ at $(i,2j+1)$. $T_d$ joins $A_{ij}A_{i+1,j}$ and $B_{ij}B_{i-1,j}$ (horizontal); $R_{s_1}$ joins $A_{ij}B_{ij}$ and $R_{s_2}$ joins $B_{ij}A_{i,j+1}$ ($B_{ij}+A_{i,j+1}=s_1+q=s_2$) (vertical). This is exactly the square grid.
- RRR: $p=s_2-s_1$, $q=s_3-s_1$ (nonzero, distinct). Put $A_{ij}$ on the triangular lattice and $B_{ij}$ at the centroid of the triangle $A_{ij},A_{i+1,j},A_{i,j+1}$; the three sums are $s_1,s_1+p=s_2,s_1+q=s_3$, and each vertex has exactly these three partners. This is the honeycomb lattice.

Both are plane bipartite tilings, and the labelling covers the orbit (each map sends a labelled vertex to a labelled vertex). Labels coincide as follows. Let $h=\gcd(p,q)$. $A_{ij}=A_{i'j'}$ (equivalently $B_{ij}=B_{i'j'}$) iff $(i-i',j-j')\in\mathbb Z(q/h,-p/h)$, a translation of the tiling; quotienting by it gives a drawing on a cylinder $\cong\mathbb C^*$. $A_{ij}=B_{kl}$ iff $(i+k)p+(j+l)q=s_1-2a$. If $h\nmid s_1-2a$ this never happens, and the cylinder drawing is the orbit graph. Otherwise fix $(u,v)$ with $up+vq=s_1-2a$; the only further identifications are $A_{ij}\leftrightarrow B_{u-i,v-j}$, which is a point reflection (half-turn) of the plane preserving the tiling (TRR: about $(u/2,v+1/2)$; RRR likewise), with no fixed vertex (it swaps the sheets). On the cylinder it is an involution $z\mapsto c/z$ with two fixed points $\pm\sqrt c$, and $z\mapsto z+c/z$ identifies the quotient with $\mathbb C$, branched at $\pm2\sqrt c$. Distinct tiling edges have disjoint interiors, so the image is a plane drawing, except that an edge through a fixed point joins $v$ to its image, i.e. maps to a loop $x\sim x$, which is not an edge of the simple orbit graph and is dropped; parallel images are kept once. So the orbit graph is drawn in the plane with at most two marked points (branch values, or in the first case the one puncture $0$ of $\mathbb C^*$), which lie off the drawing.

A cycle bounding an open disk with no marked point is even: the disk lifts homeomorphically to the cylinder and then to the plane tiling, as a cycle of the same length in a bipartite graph. A plane $K_4$ subdivision has three bounded faces, each an open disk bounded by one of its triangles, with disjoint interiors. At most two marked points lie in them, so some triangle bounds a disk without one and is even. So there is no odd-$K_4$. $\square$

Remarks. This is stronger than §1's finite observation that every candidate is almost bipartite, and does not use it. Specific far graphs can even be bipartite (TRR-far with $d=1$, $g=2$: colour by $x+\text{row}$ mod 2), but this is not needed.

## 4. Reachability in terminal graphs [exact computation]

`threemap_reach.py` (standard library; imports `twomap.graph`, `threemap.certify` and the accepted refiner `reach_fastrefine.refine` unchanged) follows the own-site construction of MOBTERM (P8d). For an atom host $X$ with signature $\sigma$:
- **Host.** $C=X\cup\text{pads}\cup I\cup\{L^{16}\}$ (shifted into $[1,L^{16}]$). For each map $c\in\sigma$ there is one *recorded pair* in $I$: $(-a,-a+d)$ for $T_d$, $(-a,a+s)$ for $R_s$, at scale $a=(j+1)\lfloor L^{16}/12\rfloor+7^{j+1}$, far out and lexicographically first. Each map's class is topped up with isolated *pad* pairs ($(t,t+d)$ or $(s-t,t)$, $t$ from an Erdős–Turán Sidon set times $B_0>4\,\mathrm{span}$) so that the recorded pair lies in $\ge T_4$ active quadruples. Only pairs of $X$ with a single relation count here: a pair with two relations (in $F_{TTR}$, $\{-g,g\}$ is both $T_{2g}$ and $R_0$) becomes an edge at the first of its two queries, which kills its quadruple with the other recorded pair. (Without this, the $T_2$ query of $F_{TTR}$ falls one quadruple short and is never asked.)
- **Run.** The target is $I$. The script asserts, on every row:
  - the run makes exactly $|\sigma|$ rule-4 queries, all "Yes", then stops: $F=I$, no vertex removed, $|\sigma|+1$ steps;
  - the terminal edge set is exactly $G_\sigma(X)$ plus the pad $K_2$'s; no edge leaves $X$, so $G[X]=G_\sigma(X)$ is an induced union of components; the dummy is isolated;
  - every edge's origin is `4yes` on the recorded pair of a map $c$ with the edge in relation $c$, and every map of $\sigma$ witnesses at least one edge of $G[X]$ (the signature of the atom is exactly $\sigma$);
  - (T0) $|U|\le24L^8$, $|F|\le12|C|/L$; (T1) $\Delta<T_1$; (T2) edge-free additive 4-sets $\le Q_4=24L^8\cdot L^3$; their max pair load $<T_4$ and max vertex load $<T_5$ (here $T_4,T_5$ are the rule thresholds, not terminal/NOTES' properties (T3)–(T4) on independent seeds, which this section does not check), so rules 4 and 5 are ineligible, and no triple is ever stored, so rules 2 and 3 are too; (T5) every edge sum lies in $F+F$ or its length in $F-F$ (also asserted inside `refine`);
  - THREEMAP §2's exact certificate (`certify`: every clique and induced-odd-hole row, exact $\alpha$) on the terminal $G[X]$.

| rows (table, $L$) | atoms | $\lvert C\rvert$ | $\Delta$ | edge-free 4-sets (max pair / vertex load) |
|---|---|---|---|---|
| ordinary, 5 | $F_{TTR}$, $g=1,2,3$ | 147 | 4 | 44 (3 / 13) |
| ordinary, 5 | $F_{TTT}$, $g=1,2$, $k=4,6,8$ | 143–147 | 3 | 38–47 ($\le3$ / $\le16$) |
| ordinary, 5 | $F_{TTT}$, $g=1,2$, $k=20$ | 131 | 3 | 452 (20 / 85) |
| ordinary, 8 | $F_{TTR}$ / $F_{TTT}$($k=4$), $g=1$ | 381 | 4 / 3 | 182 / 124 (3 / 45) |
| final, 5 ($T_4=400$) | $F_{TTR}$ / $F_{TTT}$ $k=4,6$; $g=1$ | 2395–2397 | 4 / 3 | 2439 / 784 / 781 ($\le3$ / $\le303$) |

Runtime and peak RSS: 28.5 s wall, 716 MB (the three final-table rows take ~9 s each); a second run is `cmp`-identical.

**Scope [as in MOBTERM and terminal/NOTES §3].** These are runs of the final refinement on chosen inputs $C$. Whether such a $C$ arises as an outer container from the earlier stages of the chain is not addressed here **[open]**. The [two-stage replay](THREEMAP_REACH.md) realizes all three final-table inputs as outputs of the preceding ordinary refinement. Every row is an exact finite check; "for all $g$, $k$" is **not** claimed by the computation. (The construction has the same shape for every $g$ and even $k$, with the loads of $X$'s own edge-free 4-sets growing with $k$, as the $k=20$ row shows; a proof for all $k$ would also have to bound the padded host's loads, as in MOBTERM §4.)

**Consequence for SIGFOLD's $N$.** TWOMAP §3 restricts $N$ to signatures of size $\ge3$ [paper proof]. This size cannot be raised: atoms with three-map signatures, both all-translation (TTT) and two translations plus a reflection (TTR), occur in terminal graphs, with every edge witnessed by its own record pair [exact computation]. So SIGFOLD's bound still has to count three-map signatures. TTT and TTR occur, while TRR and RRR carry no atom at all (§3, [paper proof]). For $F_{TTR}$, $B_\sigma/g_\sigma=2$ is bounded. For $F_{TTT}$ it equals $k+1$ while the family stays intersecting (one host, $\nu=1$), so this construction gives no new lower bound on the window factor beyond EP2/MOBTERM.

Reproduce: `cd experiments/erdos530/upper-terminal-hperfect && python3 -B threemap_reach.py > /tmp/q.log && cmp threemap_reach.log /tmp/q.log` (~30 s); `cd experiments/erdos530/upper-terminal-hperfect && python3 -B threemap.py > /tmp/t.log && cmp threemap.log /tmp/t.log` (~6–9 min); `python3 -B threemap.py --n0 9 --types RRR > /tmp/r.log && cmp threemap_rrr9.log /tmp/r.log` (~6–9 min).
