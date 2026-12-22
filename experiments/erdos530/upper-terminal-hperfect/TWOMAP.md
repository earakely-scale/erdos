# TWOMAP — two-map signatures carry no non-h-perfect atom (Erdős #530, BOUND P8c, t-840edb85d7)

Follow-up to [SIGFOLD.md](SIGFOLD.md) §2.4 (P8b, t-f1749d3c8b). [Script](twomap.py) · [Log](twomap.log)

**Question.** SIGFOLD §2.4 proves that one step map, or two reflections, carry no atom (a minimal non-h-perfect induced subgraph). It leaves open the two-map signatures $\{T_{d_1},T_{d_2}\}$ (two translations) and $\{T_d,R_s\}$ (a translation and a reflection).

**Answer.** Neither signature carries an atom. The proof is a [paper proof] (§1), and it is stronger than asked: for every finite $U\subset\mathbb Z$, **every subgraph** (induced or not) of the graph $G_\sigma(U)$ is t-perfect, and therefore h-perfect. So an atom $A$ of a terminal graph whose (T5) witnessing maps all lie in a two-map signature cannot exist, even though $G[A]$ need only be a spanning subgraph of $G_\sigma(A)$.

The [exact computation] (§2) finds no non-h-perfect graph and no odd-$K_4$ subgraph in the stated range.

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Notation.**
- $G_T(U)$, for $T=\{T_{d_1},T_{d_2}\}$ with $0<d_1<d_2$, has $x\sim y$ iff $|x-y|\in\{d_1,d_2\}$.
- $G_{TR}(U)$, for $TR=\{T_d,R_s\}$, has $x\sim y$ iff $|x-y|=d$ or $x+y=s$.
- An **odd-$K_4$** is a subdivision of $K_4$ in which each of the four triangles of $K_4$ becomes an odd cycle. $K_4$ itself counts as one.

## 1. Proof [paper proof]

**Theorem (Gerards–Shepherd 1998, *The graphs with all subgraphs t-perfect*, SIAM J. Discrete Math. 11).** A graph has all its subgraphs t-perfect iff it contains no *bad*-$K_4$ as a subgraph. Every bad-$K_4$ is an odd-$K_4$, so we use only the direction: no odd-$K_4$ subgraph $\Rightarrow$ every subgraph is t-perfect.

A t-perfect graph is h-perfect. The reason: STAB $\subseteq$ H(G) $\subseteq$ T(G), because the clique rows are valid for STAB and imply the edge rows. When T(G) $=$ STAB, all three are equal.

So it is enough to show that $G_\sigma(U)$ has no odd-$K_4$ subgraph. Then any subgraph $G[A]$ of it is h-perfect.

### 1.1 Two translations

Let $g=\gcd(d_1,d_2)$. Edges preserve the residue mod $g$, so $G_T(U)$ is a disjoint union of graphs $G_T(U_i)$, and dividing by $g$ makes each of them an induced subgraph of $C=\mathrm{Cay}(\mathbb Z,\{\pm a,\pm b\})$, where $a=d_1/g$, $b=d_2/g$ and $\gcd(a,b)=1$.

*(i) $a+b$ even.* Then $a$ and $b$ are both odd. Every edge changes parity, so $C$ is bipartite and has no odd cycle, hence no odd-$K_4$.

*(ii) $a+b$ odd.* The map $\phi:\mathbb Z^2\to\mathbb Z$, $(i,j)\mapsto ia+jb$, is onto (since $\gcd(a,b)=1$) with kernel $\Lambda=\mathbb Z\,v$, $v=(b,-a)$. It carries the square grid onto $C$:
- unit steps go to $\pm a$, $\pm b$;
- two grid edges with the same image are $\Lambda$-translates of each other, because $a\ne\pm b$.

So $C$ is the quotient graph of the square grid by the translation $v$. The grid's standard drawing in $\mathbb R^2$ is $v$-invariant, so $C$ is drawn without crossings in the open annulus $\mathbb R^2/\Lambda$. That annulus is homeomorphic to the punctured plane $\mathbb R^2\setminus\{0\}$.

- **Winding = parity.** Lift a closed walk of $C$ to a grid path. Its two ends differ by $w\,v$, where $w\in\mathbb Z$ is its winding number. A grid path from $p$ to $q$ has length $\equiv (q-p)_1+(q-p)_2 \pmod 2$. So the walk's length is $\equiv w(b-a)\equiv w \pmod 2$. In particular, a cycle of $C$ is odd iff its winding number around the puncture is odd.
- **A simple closed curve** in $\mathbb R^2\setminus\{0\}$ has winding number $0$ or $\pm1$ about $0$, and it is $\pm1$ iff $0$ is in its interior (Jordan curve theorem).
- **A $K_4$-subdivision $X$** drawn in the plane is 3-connected after suppressing degree-2 vertices. Its drawing has exactly four faces, bounded by the four triangle cycles $C_0$ (outer) and $C_1,C_2,C_3$, and every interior face lies inside $C_0$. The puncture $0$ lies in one face $F$:
  - if $F$ is the outer face, no triangle encloses $0$;
  - if $F$ is bounded by $C_i$ ($i\ge1$), exactly $C_i$ and $C_0$ enclose $0$.
  
  So at most two of the four triangles of $X$ wind oddly, which means at most two are odd cycles. Hence $C$, and with it $G_T(U)$, has no odd-$K_4$. $\square$

### 1.2 A translation and a reflection

The translation edges join $x$ to $x\pm d$ inside one residue class mod $d$. The reflection edges $x\sim s-x$ form a matching (the fixed point $x=s/2$ carries no loop) that maps class $r$ onto class $s-r$. So every component of $G_{TR}(\mathbb Z)$ lies in one class pair $\{r,s-r\}$.

*(i) $r\not\equiv s-r \pmod d$.* Write the two classes as $y_k=y_0+kd$ and $z_k=s-y_0-kd$. Then $y_k\sim y_{k\pm1}$, $z_k\sim z_{k\pm1}$, and $y_k\sim z_k$. This is the ladder $\mathbb Z\times K_2$, which is bipartite with colour $k+[\text{side}] \bmod 2$.

*(ii) $2r\equiv s \pmod d$.* Index the class as $y_k=y_0+kd$. Then $s-y_k=y_{j-k}$ for a fixed $j$, and the graph on the indices has $k\sim k\pm1$ and $k\sim j-k$.
Put $h=k-j/2$, so the rungs are $h\sim-h$ and the rails are $h\sim h\pm1$. Colour $h>0$ by $\lceil h\rceil \bmod 2$ and $h<0$ by $\lceil |h|\rceil+1 \bmod 2$.
- **$j$ odd** ($h$ a half-integer, never $0$). A rail inside one side changes $\lceil|h|\rceil$ by one. The rail $-\tfrac12\sim\tfrac12$ and every rung $h\sim-h$ join equal $|h|$ on opposite sides. All of these are bichromatic, so the graph is bipartite.
- **$j$ even.** Let $m=j/2$, so $y_m=s/2$ is the vertex $h=0$. On $h\ne0$ the same colouring is proper, by the same three checks. So $G-y_m$ is bipartite and every odd cycle passes through $y_m$.

  A $K_4$-subdivision $X$ through $y_m$ has a triangle avoiding $y_m$. If $y_m$ is a branch vertex, take the opposite triangle. If $y_m$ is interior to a path, take either triangle not using that path. That triangle is an even cycle, so $X$ is not an odd-$K_4$.

So $G_{TR}(U)$ has no odd-$K_4$, for any finite $U$. $\square$

The case $\{T_d,R_s\}$ also follows from Fonlupt–Uhry (almost bipartite graphs are t-perfect). Case (ii) with $j$ even is the only non-bipartite one.

**Corollary [paper proof].** Every atom of a terminal graph has a signature with $|\sigma|\ge3$ maps. Together with SIGFOLD §2.4, this covers every signature of size at most 2.

## 2. Exact computation

`twomap.py` (stdlib, with scipy used only to propose facets; it refuses `-O`) uses $D_0=7$ and $n_0=9$ by default (`--n0 10` is the extended run, log `twomap_n10.log`).

**Signature $T$:** all $0<d_1<d_2\le7$, and every connected $U$ with $\min U=0$ and $|U|\le n_0$. Translation invariance makes $\min U=0$ lossless.

**Signature $TR$:** all $d\le7$ and $s\in\{0,1\}$, and every connected $U\subseteq[-W,W]$ with $W=n_0\cdot7+7+1$ and $|U|\le n_0$.
- $s\in\{0,1\}$ is lossless, because translating $U$ by $t$ sends $s$ to $s+2t$.
- The window loses no candidate. By §1.2 every non-bipartite component contains $s/2$, so it lies within $n_0d$ of $s/2$.

**Enumeration.** Connected sets come from Wernicke's ESU, each set exactly once. ESU needs simple neighbour lists, so `esu` deduplicates them first: in $TR$ the reflection can coincide with a translation (for $d=s=1$, raw $\mathrm{nb}(0)=[-1,1,1]$). The first submission missed this and over-counted $TR$ sets (418,397 / 838,740); the candidate verdicts were unaffected, because graphs are deduplicated before testing. The script now asserts per family that no set is emitted twice, and the log opens with a regression check on that coincident edge. Off-log cross-check: for $TR$, all $d\le7$, $s\in\{0,1\}$, $n_0=6$, the fixed ESU equals, as sets and with no repeats, the family obtained by growing distinct sets one vertex at a time. A check against brute force on $d=(2,3)$, $U\subseteq[0,14]$, $|U|\le5$ gives 83 = 83, equal as sets; the sanity run is not part of the log. Graphs equal after relabelling by sorted order are tested once.

**What the range can see.** A cycle of $G_T$ with odd winding lifts to a grid path with displacement $w(b,-a)$, $|w|\ge1$. So it has length at least $a+b$, and odd cycles, and with them candidates, appear only when $(d_1+d_2)/g\le n_0$ and is odd. That explains the zero rows in the log. In $G_{TR}$ the only non-bipartite pieces come from §1.2(ii) with $s$ even.

**Candidates.** A candidate is non-bipartite, has no clique cutset, and in particular has no cut vertex; Chvátal's theorem says no atom has a clique cutset. Each candidate gets two tests:
1. **An exact odd-$K_4$ subgraph search.** It tries every 4 branch vertices of degree $\ge3$ and every choice of 6 internally disjoint branch paths, and checks the parities of the four triangles.
2. **An h-perfection test.** qhull proposes the facets of STAB; each is rationalised and then checked exactly: valid with maximum 1 over the stable sets, and with tight stable sets of rank $n$. Each must be an $x\ge0$ row, a clique row, or an induced odd-hole row $\frac{2}{k-1}x(C)\le1$. A facet of any other kind would be an atom certificate.

   The completeness of qhull's facet list is not re-proved exactly. This test is a cross-check of §1; the proof does not depend on it.

Before relying on either test, I checked both on $W_5$, $K_4$, $C_5$ and a 10-vertex odd-$K_4$. $W_5$ and the odd-$K_4$ give their non-clique facets ($\tfrac12$-rim + hub, and $\tfrac14\mathbf 1$). $K_4$ and $C_5$ pass the h-test.

**Result** [exact computation, modulo the qhull-completeness caveat for test 2 only]:

| run | signature | connected sets | distinct candidates | odd-$K_4$ | non-h-perfect facet |
|---|---|---|---|---|---|
| $n_0=9$ (`twomap.log`) | $T$ | 197,543 | 104 | 0 | 0 |
| $n_0=9$ | $TR$ | 417,088 | 1 (the triangle $\{s/2-d,s/2,s/2+d\}$) | 0 | 0 |
| $n_0=10$ (`twomap_n10.log`) | $T$ | 682,338 | 218 | 0 | 0 |
| $n_0=10$ | $TR$ | 836,283 | 1 | 0 | 0 |

The odd-$K_4$ and h-facet columns are computational results for the tested candidates only (non-bipartite, no clique cutset, distinct up to relabelling). The statement for all subgraphs is the paper proof in §1–§2.

The $T$ candidates occur only for $(d_1+d_2)/g$ odd and $\le n_0$, as §2 predicts. None is an atom, as §1 predicts.

Runtime and peak RSS:
- default $n_0=9$: 108 s, 136 MB (44 s on an unloaded machine);
- $n_0=10$: 1171 s, 339 MB (load ~11; 713 s before the fix on a less loaded machine).

Reproduce: `cd experiments/erdos530/upper-terminal-hperfect && python3 -B twomap.py > /tmp/t.log && cmp twomap.log /tmp/t.log` (~45 s). Optional: `python3 -B twomap.py --n0 10 > /tmp/t10.log && cmp twomap_n10.log /tmp/t10.log` (~12–20 min, load-dependent).

## 3. What this changes in SIGFOLD §5

- **[paper proof]** Only signatures with $|\sigma|\ge3$ carry atoms. In SIGFOLD's bound $\tau_{\rm nhp}\le\sum_\sigma 4\lceil B_\sigma/g_\sigma\rceil\nu_\sigma$, the sum runs over those signatures only, so $N$ counts signatures of size $\ge3$. For the same reason $w^*$ is a maximum over them only.
- **[open]** Whether three-map signatures (three translations; two translations and a reflection; etc.) carry atoms in reachable terminal graphs. EP2's Möbius hosts use translations $\pm1$ and $\pm D$ together with two reflections, so they have signatures of size $\ge3$, as they must. [THREEMAP.md](THREEMAP.md) (P8f) settles this for TTT and TTR: both carry infinite atom families [paper proof], and these occur as induced components of terminal graphs of the accepted refiner [exact computation, finite rows]; TRR and RRR carry no atom (no odd-$K_4$, THREEMAP §3) [paper proof].
