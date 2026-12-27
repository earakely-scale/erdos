# Two sums and one difference

Part of PRIORITY t-b90d515265 (task t-cffb370bd6). This note proves the conjecture TWO_SUMS. It extends [SINGLE_PAIR.md](SINGLE_PAIR.md), which covers one sum and one difference, and [TWO_LENGTHS.md](TWO_LENGTHS.md), which covers two differences. [Checker](two_sums_check.py) · [Log](two_sums_check.log)

**Theorem [paper proof].** Let $U\subset\mathbb Z$ be finite, let $s_1\ne s_2$ be integers and let $d\ge1$. Every graph $G$ on $U$ whose edges are pairs $\{u,v\}$ with

$$u+v\in\{s_1,s_2\}\qquad\text{or}\qquad |u-v|=d$$

is h-perfect. Any subset of the allowed pairs may be retained.

Lean: [Erdos530TwoSums](../../../../ErdosSwarm/Erdos530TwoSums.lean) checks this Theorem (`hPerfect_of_two_sums`), by a route through the folded strip that replaces the plane embedding and the Jordan curve theorem; the consequences for #530 stay on paper.

H-perfection, $\operatorname{STAB}(G)$ and $H(G)$ are as in TWO_LENGTHS.md. $H(G)$ is the set of $x\ge0$ with $x(Q)\le1$ for every clique and $x(C)\le(|C|-1)/2$ for every induced odd cycle of length at least five.

**Summary of the route.** We lift the graph to the square grid: rows alternate the two reflections and columns take the difference step. When the residue class is closed under the reflections, the deck group contains half-turns. These are rotations, not glide reflections, so the quotient is not a Möbius band. It is the plane with two cone points, and $\cos(2\pi\zeta)$ realizes it explicitly. The parity of a closed walk is a fixed combination of its winding numbers about the two cone points. Jordan's theorem bounds those winding numbers on simple cycles. Steps 4–6 of TWO_LENGTHS then apply unchanged, through the purely combinatorial Lemma A in §6.

## 1. Coordinates and orbits [paper proof]

Put $f(v)=2v-s_1$ and $\delta=s_2-s_1\neq0$. In these coordinates the three edge types read

$$f(u)=-f(v),\qquad f(u)+f(v)=2\delta,\qquad |f(u)-f(v)|=2d .$$

Write $r_1(f)=-f$ and $r_2(f)=2\delta-f$. Let $g=\gcd(d,|\delta|)$, $D=\delta/g$ and $E=d/g$. The maps $r_1,r_2$ and $f\mapsto f\pm2d$ generate all maps $f\mapsto\pm f+2gn$ with $n\in\mathbb Z$, since $r_2r_1$ is translation by $2\delta$. So each edge joins two values in one *orbit* $O=(f_0+2g\mathbb Z)\cup(-f_0+2g\mathbb Z)$. Call $O$ **self-paired** when these two classes coincide, that is, when $g\mid f_0$.

$G$ is the disjoint union of its induced subgraphs on the orbits. A disjoint union of h-perfect graphs is h-perfect: sample independent stable sets. So fix one orbit $O$ with a representative $f_0$, and write $G_O$ for the induced subgraph on $\{v\in U: f(v)\in O\}$.

Lean: [Erdos530TwoSumsCylinder](../../../../ErdosSwarm/Erdos530TwoSumsCylinder.lean) checks the cylinder case (the orbits that are not self-paired) by a reduction to TWO_LENGTHS (`hPerfect_iff_induce_twoSums`), with no grid lift or Jordan curve theorem.

## 2. The grid lift [paper proof]

Define $\lambda:\mathbb Z^2\to O$ by

$$\lambda(i,2k)=f_0+2di+2\delta k,\qquad \lambda(i,2k+1)=-(f_0+2di+2\delta k).$$

**(a) Steps.** One checks directly that $\lambda(i\pm1,j)=\lambda(i,j)\pm(-1)^j2d$. Also $\lambda(i,j+1)$ equals $r_1(\lambda(i,j))$ for $j$ even and $r_2(\lambda(i,j))$ for $j$ odd. Hence the two horizontal neighbours of $z$ carry $\lambda(z)\pm2d$. The two vertical neighbours carry $r_1\lambda(z)$ and $r_2\lambda(z)$, one each. Moreover $\lambda$ is onto $O$.

**(b) Fibres.** We find all pairs $z=(i,j)$ and $z'=(i',j')$ with $\lambda(z)=\lambda(z')$.

- If $j\equiv j'\pmod 2$, the condition reduces to $d(i'-i)+\delta(k'-k)=0$, where $j=2k$ or $2k+1$. Equivalently, $z'-z\in\mathbb Z\,T$ with $T=(D,-2E)$.
- If $j=2k$ and $j'=2k'+1$, the condition is $f_0=-d(i+i')-\delta(k+k')$. This is solvable only when $g\mid f_0$, i.e. when $O$ is self-paired. Then the solutions $(A,K)=(i+i',k+k')$ form one coset $(A_0,K_0)+\mathbb Z(D,-E)$. With $B=2K+1$ we get $z'=(A-i,B-j)$, the **half-turn** about $(A/2,B/2)$. The case $j$ odd is symmetric.

Let $\Gamma$ consist of the translations by $nT$, together with these half-turns in the self-paired case. Then $\lambda(z)=\lambda(z')$ if and only if $z'\in\Gamma z$, and $\Gamma$ is a group of automorphisms of the grid graph. Because $B$ is odd, a centre $(A/2,B/2)$ is never a lattice point. It is either the centre of a unit square ($A$ odd) or the midpoint of a vertical unit segment whose two ends lie in one fibre ($A$ even). Call such a segment a **loop segment**. Its ends carry a value $f$ with $r_1f=f$ or $r_2f=f$, that is, $f\in\{0,\delta\}$. It represents no edge, because $u+u=s$ is not an allowed pair.

**(c) Parity.** Write $\pi(\gamma)\in\mathbb Z/2$ for the parity of $(i'+j')-(i+j)$ when $z'=\gamma z$. It does not depend on $z$: it is $\pi(nT)=nD$ for a translation, and $A+B\equiv A+1$ for a half-turn. Thus $\pi:\Gamma\to\mathbb Z/2$ is a homomorphism. A half-turn is odd exactly when its centre is the midpoint of a loop segment.

**(d) Edges.** Let $uv$ be an edge of $G_O$. Call it *horizontal* if $|f(u)-f(v)|=2d$ and *vertical* otherwise. A pair that is both a difference pair and a sum pair counts as horizontal. By (a), every lift $z$ of $u$ has exactly one grid neighbour $z'$ in the chosen direction with $\lambda(z')=f(v)$. These unit segments form a single $\Gamma$-orbit $\mathcal E(uv)$, because the lifts of $u$ form one $\Gamma$-orbit and $\Gamma$ maps horizontal segments to horizontal ones. No segment of $\mathcal E(uv)$ is a loop segment, because $u\ne v$.

## 3. An embedding in the plane [paper proof]

Fix an $\mathbb R$-linear bijection $\zeta_0:\mathbb R^2\to\mathbb C$ with $\zeta_0(T)=1$.

- **Cylinder case** ($O$ not self-paired). Put $\zeta=\zeta_0$ and $\Phi(z)=e^{2\pi i\zeta(z)}$. The translation by $nT$ acts as $\zeta\mapsto\zeta+n$.
- **Cone case** ($O$ self-paired). Fix a half-turn $\rho_0\in\Gamma$ with centre $c_0$, and put $\zeta(z)=\zeta_0(z-c_0)$ and $\Phi(z)=\cos(2\pi\zeta(z))$. By (b), every centre has the form $c=c_0+\tfrac t2T$ with $t\in\mathbb Z$, and every $t$ occurs. The half-turn about $c$ acts as $\zeta\mapsto t-\zeta$. Hence $\Gamma$ acts exactly as the maps $\zeta\mapsto\pm\zeta+n$ with $n\in\mathbb Z$.

In both cases $\Phi(z)=\Phi(z')$ if and only if $z'\in\Gamma z$. For the cosine this is because $\cos a=\cos b$ exactly when $b\in\pm a+2\pi\mathbb Z$.

Map each vertex $v$ of $G_O$ to $\Phi$ of any of its lifts, and each edge $uv$ to $\Phi(e)$ for any $e\in\mathcal E(uv)$. Both are well defined because $\Phi$ is $\Gamma$-invariant. Let $P$ be $\{0\}$ in the cylinder case and $\{1,-1\}$ in the cone case.

**Claim.** This is an embedding of $G_O$ in $\mathbb C\setminus P$.

- *Distinct vertices go to distinct points.* Fibres of $\lambda$ and of $\Phi$ on lattice points are the same $\Gamma$-orbits.
- *Each $\Phi(e)$ is an arc.* Suppose $x\ne y$ are points of $e$ with $\Phi(x)=\Phi(y)$. Then $y=\gamma x$ for some $\gamma\ne1$. If $y$ is interior to $e$, the unit segments $e$ and $\gamma e$ share an interior point, so $\gamma e=e$. An element of $\Gamma$ other than the identity maps a unit segment onto itself only if it is the half-turn about the segment's midpoint, which would make $e$ a loop segment. If $y$ is an end of $e$, then so is $x=\gamma^{-1}y$, and the two ends would lie in one fibre, again a loop segment.
- *Distinct edges have disjoint interiors.* If interior points of $e\in\mathcal E(uv)$ and $e'\in\mathcal E(u'v')$ have the same image, then $\gamma e=e'$ for some $\gamma\in\Gamma$. So $\mathcal E(uv)=\mathcal E(u'v')$ and the two edges coincide.
- *No vertex lies inside an edge.* $\Gamma$ preserves lattice points.
- *The image avoids $P$.* $\Phi=\pm1$ exactly at the half-turn centres, where $\zeta\in\tfrac12\mathbb Z$. A square centre lies on no unit segment. The midpoint of a loop segment lies on no other unit segment. The exponential never vanishes.

The image of $G_O$ is therefore a plane graph. In the cone case it misses the two cone points $\pm1$; in the cylinder case it misses $0$.

## 4. Parity equals a sum of winding numbers [paper proof]

Let $W=(v_0,v_1,\ldots,v_\ell=v_0)$ be a closed walk in $G_O$. Choose a lift $z_0$ of $v_0$. Let $z_{r+1}$ be the other end of the segment of $\mathcal E(v_rv_{r+1})$ that starts at $z_r$. This gives a grid path $Z$ of length $\ell$ from $z_0$ to $z_\ell=\gamma_Wz_0$ with $\gamma_W\in\Gamma$. The grid is bipartite, so $\ell\equiv\pi(\gamma_W)\pmod2$. The curve $\Phi\circ Z$ traces the image of $W$ and avoids $P$. Write $w_p(W)$ for its winding number about $p$.

**Cylinder case.** We have $\arg e^{2\pi i\zeta}=2\pi\operatorname{Re}\zeta$ continuously along $Z$. So $w_0(W)=\operatorname{Re}(\zeta(z_\ell)-\zeta(z_0))=n$ when $\gamma_W$ is the translation by $nT$, and therefore $\ell\equiv nD=D\,w_0(W)$.

**Cone case.** Along $Z$ we have $\Phi-1=-2\sin^2(\pi\zeta)$ and $\Phi+1=2\cos^2(\pi\zeta)$, and neither factor vanishes. With continuous arguments, $w_{1}(W)=\Delta\arg\sin(\pi\zeta)/\pi$ and $w_{-1}(W)=\Delta\arg\cos(\pi\zeta)/\pi$, both integers. Let $\gamma_W$ act as $\zeta\mapsto\sigma\zeta+n$. Then

$$\sin\pi(\zeta+n)=(-1)^n\sin\pi\zeta,\qquad \sin\pi(n-\zeta)=(-1)^{n+1}\sin\pi\zeta,\qquad \cos\pi(\pm\zeta+n)=(-1)^n\cos\pi\zeta .$$

Comparing the values at the two ends of $Z$ gives $w_{-1}\equiv n$ in both cases. It also gives $w_1\equiv n$ for a translation and $w_1\equiv n+1$ for a half-turn.

Put $\pi_+=\pi(\rho_0)$, the parity of the half-turn about the point mapped to $1$. Put $\pi_-=\pi_++D$, the parity of the half-turn $\zeta\mapsto1-\zeta$ about the point mapped to $-1$. The translation by $nT$ has parity $nD$. The half-turn $\zeta\mapsto n-\zeta$ is $T^n\rho_0$, with parity $\pi_++nD$. In both cases

$$\ell\ \equiv\ \pi_+\,w_1(W)+\pi_-\,w_{-1}(W)\pmod 2. \tag{P}$$

Check: a translation gives $\pi_+n+(\pi_++D)n\equiv nD$, and a half-turn gives $\pi_+(n+1)+(\pi_++D)n\equiv\pi_++nD$.

By (c), a cone point is **odd** ($\pi_\pm=1$) exactly when its half-turns fix a loop segment, i.e. when its fibre contains $f=0$ or $f=\delta$. In the original labels these are $v=s_1/2$ and $v=s_2/2$. The cone point is odd when that half-integer is an integer whose $f$-value lies in $O$, whether or not the site belongs to $U$. For example, the triangle $\{c-d,c,c+d\}$ of SINGLE_PAIR.md, with $c=s_1/2$, winds once around the odd cone point.

## 5. Simple cycles [paper proof]

Lean: [Erdos530FoldedStrip](../../../../ErdosSwarm/Erdos530FoldedStrip.lean) checks that every finite subgraph of the *folded strip* (the square grid on $\mathbb Z\times\{0,\ldots,E-1\}$ with folds of its first and last rows) is h-perfect (`hPerfect_of_le_foldedStrip`), without the Jordan curve theorem; identifying the cone case with the folded strip is not part of that module.

Define an integer $L(W)$ for closed walks:

- in the cylinder case, $L=w_0$ if $D$ is odd and $L=0$ if $D$ is even;
- in the cone case, $L=\pi_+w_1-\pi_-w_{-1}$, with $\pi_\pm\in\{0,1\}$.

$L$ is additive: winding numbers add over the edges of a 1-cycle. By (P), $L(W)\equiv\ell$ modulo 2 for every closed walk.

Let $C$ be a simple cycle of $G_O$ with $|C|\ge3$. Its image is a simple closed curve by §3. By the Jordan curve theorem its winding number about a point off the curve is $0$ outside and $\varepsilon$ inside, for one sign $\varepsilon=\pm1$, the orientation. Hence $w_0(C)\in\{0,\pm1\}$, and in the cone case $w_1(C),w_{-1}(C)\in\{0,\varepsilon\}$. In every case $|L(C)|\le1$. Indeed, when both cone points are odd, $L=w_1-w_{-1}\in\{0,\pm1\}$.

The checker tests the same statement on the grid, for every simple cycle of every full support graph on windows of up to 20 sites. No simple cycle has holonomy $\pm nT$ with $n\ge2$, and every cycle's length parity equals $\pi(\gamma_C)$. That is exactly what Jordan's theorem forbids and what (P) asserts at the level of $\Gamma$ (§8).

## 6. Lemma A: a parity functional gives h-perfection [paper proof]

Lean: [Erdos530ParityFunctional](../../../../ErdosSwarm/Erdos530ParityFunctional.lean) checks Lemma A only (`hPerfect_of_parity_functional`); the lift, embedding and winding-number steps remain on paper.

**Lemma A.** Let $G$ be a finite simple graph, and let $L$ be a homomorphism from its integer cycle space to $\mathbb Z$ satisfying:

1. $L(C)\equiv|C|\pmod2$ for every closed walk $C$, and
2. $|L(C)|\le1$ for every simple cycle $C$, in either orientation.

Then $G$ is h-perfect.

*Proof.* Fix a spanning forest $F$. For an oriented non-forest edge $e$, put $k(e)=L(C_e)$, where $C_e$ is its fundamental cycle traversed along $e$. Put $k=0$ on forest edges, and $k(\bar e)=-k(e)$ for the reversed orientation. A 1-cycle minus the combination of fundamental cycles given by its non-forest coefficients is a cycle supported on a forest, hence zero. So $\sum_{e\in C}k(e)=L(C)$ for every closed walk $C$.

Colour each tree of $F$ properly by $c:V\to\{0,1\}$. For a non-forest edge $uv$, the tree path between its ends has length $|C_e|-1$, so $c_u+c_v\equiv|C_e|-1\equiv k(e)+1$ by condition 1. For a forest edge, $c_u+c_v\equiv1=k(e)+1$. Hence $n_{uv}=c_v-c_u-k_{uv}$ is an odd integer, $n_{vu}=-n_{uv}$, and $\sum_{C}n=-L(C)$ around every closed walk.

Let $x\in H(G)$ and $s_{uv}=1-x_u-x_v\ge0$. By TWO_LENGTHS step 4, every odd cycle satisfies $\sum_{e\in C}s_e\ge1$. That step uses only the clique rows (for triangles) and the induced-hole rows. Consider the difference constraints $\varphi_v-\varphi_u\le n_{uv}+s_{uv}$ on both orientations of each edge.

- A simple directed cycle of length at least 3 has weight $-L(C)+\sum s$. This is nonnegative when $L(C)=0$. When $L(C)=\pm1$, the cycle is odd by condition 1, so $\sum s\ge1$.
- A 2-cycle on one edge has weight $2s_{uv}\ge0$.

Every directed closed walk splits into such cycles, so there is no negative cycle. Shortest-path distances from an added source give $\varphi$ with $|\varphi_v-\varphi_u-n_{uv}|\le s_{uv}$.

Finish as in TWO_LENGTHS step 6. Put $\theta_v=\varphi_v/2\in\mathbb R/\mathbb Z$ and give $v$ the arc of length $x_v$ centred at $\theta_v$. Since $n_{uv}$ is odd, $\theta_v-\theta_u\equiv\tfrac12+\tfrac e2$ with $|e|\le s_{uv}$. So the circle distance between the centres is at least $(1-s_{uv})/2=(x_u+x_v)/2$, and adjacent arcs have disjoint interiors. A uniform point of the circle selects a stable set containing each $v$ with probability $x_v$. So $x\in\operatorname{STAB}(G)$. $\square$

The arcs make the construction explicit. When $L\equiv0$ it reduces to the bipartite interval rounding of TWO_LENGTHS step 2.

## 7. Proof of the theorem [paper proof]

Lean: [Erdos530TwoSumsCone](../../../../ErdosSwarm/Erdos530TwoSumsCone.lean) checks the reduction of the cone case to one explicit graph on $\mathbb Z$, `coneModel` (`hPerfect_selfPaired_of_coneModel`); [Erdos530TwoSums](../../../../ErdosSwarm/Erdos530TwoSums.lean) checks h-perfection of its finite subgraphs (`hPerfect_of_le_coneModel`).

By §1 it suffices to treat each $G_O$. By §4 and §5, $L$ satisfies conditions 1 and 2 of Lemma A on $G_O$. Every closed walk and every simple cycle of $G_O$ was covered there, for any retained edge subset. So $G_O$ is h-perfect, and so is $G$. $\square$

**Remarks.**

- *Faces (not used in the proof).* The full support graph on a window is a plane graph whose odd faces surround odd cone points, so it has at most two odd faces. TWO_LENGTHS' graphs (the cylinder, two ends) have the same property. Lemma A with the winding functional is the same argument in both cases.
- *The sketch in the task.* A class mapped to itself by a reflection gives half-turns in the lift, because consecutive rows alternate the two reflections. A glide reflection would reverse orientation, but a half-turn preserves it. So the self-paired case is a plane with two cone points, not a Möbius band.
- *The single-pair case.* If no $s_2$-edge is retained, only the cone point of $s_1/2$ can carry odd cycles. This is consistent with SINGLE_PAIR.md, where every induced odd cycle surrounds $c=s_1/2$. The theorem here does not need that finer description.

## 8. Exact computation

[Checker](two_sums_check.py), stdlib Python with exact integer and `Fraction` arithmetic. It imports the accepted `search/graphs.py` (canonical forms, clique-cutset atoms), `exact7/verify_facets.py` (exact cube clipping) and `terminal-census/census.py` (cliques, holes, certificates). None of them is modified.

**Parameters.** On the window $\{0,\ldots,N-1\}$, every $s_1<s_2$ in $[1,2N-3]$ (the sums of two distinct sites) and every $d\le N-1$ is used, plus "no difference edge", which stands for every $d\ge N$. Parameters are taken up to the reflection $v\mapsto N-1-v$. Sums outside $[1,2N-3]$ give no edges and are covered by smaller supports. Graphs on fewer sites, or on any $N$ consecutive integers, are covered by translation and isolated vertices.

1. **Every edge subset [exact computation].** The support graphs are closed under single-edge deletion, deduplicated by canonical form with isolated vertices removed. Each subgraph is split into clique-cutset atoms. Each atom class is certified by clipping the unit cube with its maximal-clique and induced odd-hole rows, and comparing the vertex set with the stable-set indicators (`verify_graph` asserts equality).

   | $N$ | parameter triples | support graphs (iso.) | edge subsets (iso.) | atom classes | stable-set vectors recovered |
   | ---: | ---: | ---: | ---: | ---: | ---: |
   | 9 | 504 | 220 | 3,497 | 186 (largest order 9) | 9,350 |
   | 10 | 720 | 344 | 13,651 | 579 (largest order 10) | 46,890 |

   Every edge subset of every $\{s_1,s_2,d\}$ support on 9 or 10 consecutive integers is h-perfect. This extends REALIZE's $n\le8$ finding to $N=9,10$.

2. **Full support graphs on larger windows [exact computation].** Each support graph, up to isomorphism, is split into atoms and clipped. Induced subgraphs of h-perfect graphs are h-perfect, so this covers every induced subgraph of these supports, i.e. every site subset of the window with all allowed pairs retained.

   On $N=11$ there are 507 support classes and 92 atom classes (largest order 11), with 7,850 vectors. On $N=12$ there are 687 classes and 109 atom classes (largest order 12), with 14,327 vectors. All are h-perfect.

3. **Holonomy of simple cycles [exact computation].** For each full support graph, the checker lifts every vertex to the grid of §2 with exact integer $\lambda$, and lifts every simple cycle edge by edge. It asserts that the cycle length parity equals the grid parity of the holonomy. It also asserts that a translation holonomy is $0$ or $\pm T$, never a larger multiple. Every simple cycle of every edge subset is among these.

   Windows $N=9,12,16,20$, with every $d\le N-1$, have 1,799, 10,525, 85,644 and 673,360 simple cycles. Every holonomy is the identity, $\pm T$ or a half-turn. Odd cycles occur only with odd holonomy, as (P) requires. The log gives the counts by type and parity.

4. **Negative controls [exact computation].** Both are taken from realize.log. REALIZE's $W_5$ witness (M3, family (b)) has sites $(5,1,6,4,2,3)$, sums $9,7$ and differences $2,1$. M1, in family (b) with one sum, has sites $(6,5,3,1,4,2)$, sum $7$ and differences $2,1$. For each, `census.check_point` verifies exactly that the recorded point satisfies every clique and odd-hole row, and that its weighted value exceeds $\alpha_w$. Both are found not h-perfect, as they must be: each uses two differences, which places it outside the theorem.

Runtime and peak memory: one run of the default command took 14 min 51 s wall time on a shared 4-core machine, with a peak of 22 MB resident. By part, it took about 3 min for $N\le10$ subsets, 1–5 min per full window and 30 s for the cycles. Reproduce from this directory with

~~~sh
python3 -IB two_sums_check.py > /tmp/erdos530-two-sums.log
cmp two_sums_check.log /tmp/erdos530-two-sums.log
~~~

## Consequence for Erdős #530

Labels are as in SINGLE_PAIR.md (T5). An edge witnessed by a recorded pair $a<b$ satisfies $x+y=a+b$ or $|x-y|=b-a$. Two recorded pairs therefore give at most the labels $\{s_1,s_2,d_1,d_2\}$.

**Corollary [paper proof].** Take an atom, or any graph, whose edges are each witnessed by one of two recorded pairs. It is h-perfect unless every such labelling uses both differences $d_1\neq d_2$ and at least one sum. Indeed, label sets avoiding $d_2$ fall under this theorem (two sums) or under SINGLE_PAIR (one sum). Label sets with no sum fall under TWO_LENGTHS. With clique gluing (TWO_LENGTHS, "Clique gluing"), this applies atom by atom.

This is sharp in the following sense [exact computation, REALIZE.md finding 2]: one sum with two differences already realizes 22 of the 26 minimal obstructions on at most 8 vertices, including M1, used as a control above.

So the counting in t-faf809b0e7 and msg 49928 may restrict to atoms whose two-pair labelling needs both differences and a sum.

**Open.** Atoms with heavy edges, or witnesses from three or more recorded pairs, are not covered. The frequency of label sets $\{s,d_1,d_2\}$ and $\{s_1,s_2,d_1,d_2\}$ among reachable terminal atoms is also open.
