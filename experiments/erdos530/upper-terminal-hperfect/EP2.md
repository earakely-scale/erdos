# EP2 — can $B$ be replaced by $\Delta$ in P8's cover bound? (Erdős #530, BOUND P9, t-a227601d8f)

**Question (P9).** P8 (EP.md §2) proves $\tau\le 2B\nu$ for every family of connected induced subgraphs of a two-pair host, where $B=\max(D\cup\{|s_2-s_1|\})$. Is $\tau\le f(\nu,\Delta)$ for odd-$K_4$ atoms?

**Outcome: (a), certified on four members; the infinite trend is [conjectured] (§5 names the two missing steps).** Two-pair hosts with $\Delta=4$ realise, as **induced** subgraphs, odd subdivisions of the Möbius grid $M(k,k)$.
- In every such host, **$\nu\le1$** for odd-$K_4$ atoms, and for every family of non-bipartite induced subgraphs. This is a [paper proof] for all odd $k$ (§2).
- **$\tau\ge(k-1)/2$** is an [exact computation] for $k=3,5,7,9$. Across the four hosts $B$ grows from 119 to 173 and $\tau/\nu$ from 1 to 4.
- So along this family $\tau/\nu$ grows linearly in $B$ while $\Delta$ stays fixed, and P8's factor $B$ has the right order.

Labels: **[paper proof]**, **[exact computation]**, **[conjectured]**, **[open]**.

## 1. Construction

**$H=M(k,L)$** ($k,L$ odd) is the $k\times L$ grid (rows $0..k-1$, columns $0..L-1$) plus the closure edges $(r,L-1)\sim(k-1-r,0)$. It has maximum degree 4.

**Host.** The host has sums $S=\{0,\delta\}$ and lengths $\{1,D\}$, and its sites are $\pm f$ with $f$ large. For $p=f>0$ the neighbours are $f\pm1$, $f\pm D$, $-f$ and $\delta-f$, so $\Delta\le6$. In the $(i,j)$ coordinates $f=F_0+i+Dj$, the layer $p>0$ is a grid. The rungs $f\sim-f$ and $f\sim-(f-\delta)$ join it to the mirror layer. A path that alternates $+f\to-f\to+(f+\delta)$ jumps $\delta$ columns, which lets one path cross another without touching it.

**Embedding.** `ep2.route` places the branch vertices on a lattice of spacing 9 and routes every edge of $H$ as a path of **odd** length. It uses BFS over (site, parity) states and keeps every interior site non-adjacent to all sites placed before it. `check_embedding` then recomputes $G[X]$ from the sites alone and asserts that its edge set is **exactly** the union of the routed paths. So $G[X]$ is an induced odd subdivision of $H$, and $\Delta(G[X])=4$ [exact computation].

Parameters (from `ep2.log`): $\delta=5$, $D=9(k+10)+2$, so $B=D=119,137,155,173$ and $n=161,487,989,1667$ for $k=3,5,7,9$.

## 2. $\nu\le1$ [paper proof]

**(i) Parity.** Colour $(r,c)$ by $r+c \bmod 2$. Grid edges join different colours. A closure edge joins $r+L-1$ and $k-1-r$, which differ by $2r+L-k\equiv0$ since $k$ and $L$ are odd, so it joins equal colours. Hence every cycle $C$ of $H$ has $|C|\equiv t(C)\pmod 2$, where $t(C)$ is the number of closure edges on $C$. Odd subdivision preserves this, so the odd cycles of $G[X]$ are exactly the subdivisions of cycles with $t$ odd. (`ep2.signed_colouring` checks this on each host: it 2-colours $G[X]$ with every edge bichromatic except the first edge of each closure path.)

**(ii) Odd cycles meet.** Let $\tilde H$ be the cylinder grid on rows $0..k-1$ and columns $\mathbb Z_{2L}$. Map $(r,c)\mapsto(r,c)$ for $c<L$ and $(r,c+L)\mapsto(k-1-r,c)$. This is a 2-fold covering $\tilde H\to H$: horizontal and vertical edges lift to themselves, and the closure edges are the two seams. Its deck involution is $\tau(r,c)=(k-1-r,c+L)$.

Draw $\tilde H$ in a closed annulus $A$, with row $r$ on the circle of radius $1+r$ and column $c$ at angle $\pi c/L$. Then $\tau$ is the restriction of the homeomorphism $(\rho,\theta)\mapsto(k+1-\rho,\theta+\pi)$ of $A$. This homeomorphism has no fixed point and swaps the two boundary circles.

A cycle $C$ of $H$ with $t(C)$ odd changes sheet an odd number of times per turn, so it lifts to **one** cycle $\tilde C$ of length $2|C|$, with $\tau(\tilde C)=\tilde C$.
- If $\tilde C$ were contractible in $A$, it would bound a unique closed disk $\Delta\subset A$. Then $\tau(\Delta)=\Delta$, and Brouwer gives a fixed point, which is a contradiction. So $\tilde C$ separates the two boundary circles.
- $\tau$ swaps the two components of $A\setminus\tilde C$, because it swaps the boundary circles and fixes $\tilde C$.
- Suppose $C_1$ and $C_2$ are vertex-disjoint with $t$ odd. Their lifts are disjoint. The lift $\tilde C_2$ is connected, so it lies in one component of $A\setminus\tilde C_1$. But $\tau(\tilde C_2)=\tilde C_2$ lies in the other component, which is a contradiction.

So any two odd cycles of $G[X]$ intersect. An odd-$K_4$ atom contains an odd cycle (a face). So does any non-bipartite graph, and in particular any non-h-perfect graph. Therefore **$\nu\le1$** for odd-$K_4$ atoms and for minimal non-h-perfect induced subgraphs, for every $k$ and with no size cap. ∎

**Lean (P9dg):** [`Erdos530MobiusPacking`](../../../ErdosSwarm/Erdos530MobiusPacking.lean) checks (ii) for the grid $M(k,k)$ itself, $k$ odd, by an elementary mod-2 count: two odd closed walks share a vertex, so there are no two disjoint odd-face $K_4$ subdivisions. The step to the hosts $G[X]$ stays on paper.

**Lean (P9di):** [`Erdos530MobiusPackingRouted`](../../../ErdosSwarm/Erdos530MobiusPackingRouted.lean) carries this to the graphs `routed` obtained from $M(k,k)$, $k$ odd, by odd subdivision: of two disjoint vertex sets, one induces an h-perfect subgraph. That $G[X]$ is such a graph stays on paper.

## 3. Lower bound on $\tau$ [exact computation]

`ep2.family` builds explicit odd-$K_4$ subdivision **subgraphs** of $H$:
- a row-pair loop $A$ = rows $\{a,k-1-a\}$ (a cycle with $t=2$),
- four points on $A$,
- two disjoint chords outside $A$, routed by parity BFS so that all four faces are odd.

`verify_k4` checks each one: six internally disjoint paths along edges of $H$, with every face odd. In $G[X]$ each member becomes $U$ = the branch images plus the full routed paths of its edges. $G[X]$ has no chords, so $G[U]$ is the subdivision of that subgraph, and **every $U$ is re-checked by P8's `ep.check_atom` from the sites** (imported, not copied). All of them are triangle-free odd-$K_4$ atoms.

$\tau$ and $\nu$ over this family come from exact MILP (`ep.solve_pack_cover`, with the hitting set and packing re-verified using integers). The family is a subset of all atoms, so $\tau_{\rm family}$ is a **lower bound** for $\tau$ over all atoms of $G[X]$. No size cap is involved.

| host | $n$ | $\Delta$ | $B$ | family atoms (sizes) | $\tau\ge$ | $\tau_f$ (family) | $\nu$ | tw |
|---|---|---|---|---|---|---|---|---|
| $M(3,3)$ | 161 | 4 | 119 | 7 (114–119) | 1 | 1.0000 | 1 | $3\le$ tw $\le20$ |
| $M(5,5)$ | 487 | 4 | 137 | 170 (158–262) | 2 | 1.6000 | 1 | $5\le$ tw $\le46$ |
| $M(7,7)$ | 989 | 4 | 155 | 1183 (198–384) | 3 | 2.2245 | 1 | $7\le$ tw $\le43$ |
| $M(9,9)$ | 1667 | 4 | 173 | 4764 (232–510) | 4 | 2.8532 | 1 | $9\le$ tw $\le94$ |

Inside $H$ alone (Part 1 of the log) the same family gives $\tau_{\rm family}=(k-1)/2$ for $k=3,\dots,13$. The script asserts this equality.

**Upper bound [paper proof].** Every odd cycle uses a closure edge, and every closure edge has an endpoint in column 0. So the $k$ branch images of column 0 hit every atom, and $(k-1)/2\le\tau\le k$ for the four hosts. The family alone has $\tau_{\rm family}\le(k-1)/2$: every member contains a whole row-pair loop, so one vertex per loop hits it.

**Treewidth.**
- Upper bound [exact computation]: `fold_bandwidth` is the bandwidth of the fold order (sort by $|2p-s_1|$), checked on every edge. It gives tw $\le$ pw $\le$ bandwidth.
- Lower bound [paper proof + exact computation]: `grid_subgraph_ok` verifies that every edge of the $k\times k$ grid is a routed path, so $G[X]$ contains a subdivision of the $k\times k$ grid, whose treewidth is $k$. Subdivision and taking subgraphs do not lower treewidth below that of the grid, so tw $\ge k$. The bounded-pathwidth route ($\tau\le(\mathrm{pw}+1)\nu$) therefore cannot work at bounded $\Delta$.

## 4. Conjecture

**[conjectured]** For every odd $k$, the host of §1 exists with $\Delta=4$ and $B=O(k)$. Its odd-$K_4$ atoms satisfy $\nu=1$ and $\tau\ge(k-1)/2$. Hence there is no $f$ with $\tau\le f(\nu,\Delta)$ on two-pair hosts, and $\tau/\nu=\Theta(B)$ is attainable along the family, so P8's $2B$ is tight up to a constant factor.

## 5. What is missing

1. **Embedding for all $k$** [open on paper; computed for $k\le9$]. A paper version of the routing, i.e. an explicit placement of the $\delta$-jump crossings for the $k$ closure paths, would make the family infinite. The router's cost grows quickly with $k$: $k=9$ takes 67 s. [EP4.md](EP4.md) (P9d) now gives such an explicit placement for every odd $k$, with $B=D=13k$ and a case-by-case no-chord proof, checked exactly for $k\le25$.
2. **$\tau_{\rm family}\ge(k-1)/2$ for all $k$** [open on paper; exact for $k\le13$ in $H$ and $k\le9$ in the hosts]. A natural route: if $|Z|<(k-1)/2$, some row-pair loop $A$ avoids $Z$. One then needs two $Z$-free disjoint chords of the right parity outside $A$, using $Z$-free columns and the middle row.

Whether the atoms used are **non-h-perfect** is not checked, so $\tau$ for the family of minimal non-h-perfect subgraphs in these hosts stays **[open]**. $\nu_{\rm nhp}\le1$ does hold (§2).

## 6. What this means for P3

P3 needs about $\varepsilon m$ deletions. Here $\tau\le k=O(\sqrt n)$, since $n\asymp 20k^2$, so these hosts don't threaten a deletion set of size $o(n)$. What they show is that no argument using only $\nu$ and $\Delta$ can bound $\tau$. Any bound for terminal graphs must use the scale: P8's $\tau\le w\nu\le2B\nu$ (here $w\ll B$), or a bound on how large $B$ (or the window count $w$) can be relative to $m/\nu$ in a terminal refinement. The remaining P3 step in the two-pair class is therefore **$\nu\cdot w=o(m)$** for terminal graphs. An $f(\nu,\Delta)$ bound would not suffice, and if §4 holds it does not exist.

## Reproduce

```
python3 experiments/erdos530/upper-terminal-hperfect/ep2.py > ep2.log
```
One run took 2 min 15 s wall with peak RSS 1.22 GB (`/usr/bin/time -v`); most of the memory goes to the $k=9$ MILP over 4764 atoms. A second run reproduced `ep2.log` byte for byte (`cmp`). It uses stdlib plus scipy through `ep.solve_pack_cover`, imports `ep.py` (P8), is deterministic (seeded routing order), prints timings to stderr only, and refuses to run without assertions.
