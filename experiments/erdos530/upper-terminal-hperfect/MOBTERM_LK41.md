# MOBTERM_LK41: τ_nhp(F) ≤ 65, and 61 of the 62 large put-back pieces decided

Erdős #530, BOUND P9ce (t-3eeaed8d28). This note takes up the first [open] item of [MOBTERM_LK36 §5](MOBTERM_LK36.md). $F$ is LK20's final graph for $L=10$ (2,403 sites, 3,077 edges). $T$ is `mobterm_lk32.T` (66 sites, $F-T$ h-perfect). [Script](mobterm_lk41.py) · [Log](mobterm_lk41.log) · [Atoms](mobterm_lk41_atoms.json)

Labels: **[paper proof]**, **[exact computation]**, **[evidence]**, **[open]**.

**Outcome.**

- $F-(T\setminus\{20909\})$ is h-perfect, so $\tau_{\rm nhp}(F)\le 65$ (was 66). [paper proof + exact computation, §2]
- For 60 of LK36's 62 large-piece sites $v$, the graph $F-(T-v)$ is not h-perfect. [exact computation, §1]
- Only $v=-24513$ is undecided. [open, §4]

## 1. Status of the 62 sites

| status | sites |
|---|---|
| **not h-perfect** (60) | −24079, −23119, −21988, −21295, −20924, −19704, −19567, −19351, −19338, 12687, 12705, 13278, 13442, 13660, 13669, 13824, 14042, 14242, 14397, 14615, 14779, 14806, 14815, 15006, 15161, 15388, 15570, 15734, 15934, 15961, 16307, 16534, 16689, 16725, 16880, 17298, 17453, 17644, 17871, 18217, 18408, 18444, 18635, 18790, 18981, 19208, 19363, 19590, 19772, 19963, 20536, 21282, 21300, 21864, 22246, 22437, 22819, 23127, 24846, 28087 |
| **h-perfect** (1) | 20909 (§2) |
| **undecided** (1) **[open]** | −24513 (§4) |

The atoms have 6 to 860 vertices; 21 of them have at most 28. The log gives the size, $w\cdot x$ and $\alpha_w$ for each.

**What is checked for each negative [exact computation].** The data file stores a vertex set $S\ni v$, integer weights $w\ge0$ and a point $x=X/d$ with $d\in\{3,5\}$. In integer arithmetic the script checks:

1. $S\subseteq V(F)$ and $S\cap T=\{v\}$, so $F[S]$ is an induced subgraph of $F-(T-v)$.
2. $x\in$ HSTAB$(F[S])$: $x\ge0$, every maximal-clique row, and every odd-cycle row (which include the odd-hole rows). Put $\ell(uv)=1-x_u-x_v\ge0$. For an odd cycle $C$, $\ell(C)=|C|-2x(C)$, so $x(C)\le(|C|-1)/2$ if and only if $\ell(C)\ge1$. The script finds the least length of an odd closed walk from each vertex of an odd cycle transversal; every odd cycle meets the transversal.
3. $\alpha_w(F[S])$ exactly: it enumerates the stable subsets of the transversal (2 vertices in all 60 cases). For each one the rest is bipartite, and the maximum weight is $w(V)$ minus an integer maximum flow. The script also exhibits a stable set of that weight, so both bounds are checked.
4. $w\cdot x>\alpha_w$.

**Why this suffices [paper proof].** $w\cdot y\le\alpha_w$ holds on STAB$(F[S])$, so $x\in$ HSTAB∖STAB and $F[S]$ is not h-perfect. h-perfection passes to induced subgraphs, so $F-(T-v)$ is not h-perfect.

**The large pieces themselves.** In all 60 cases $S$ lies in LK36's large piece $P_v$, so $P_v$ is not h-perfect either. The script checks this in one of two ways.

- *56 sites [paper proof + exact computation].* $F[S]$ has no clique cutset (deleting any clique, including the empty one, leaves it connected), and $S$ contains two non-adjacent vertices of the odd $K_4$ that LK36 found in $P_v$. LK36 obtains its pieces from $F-(T-v)$ by splitting into blocks and then along clique cutsets. At each split along a clique $K$, $S\setminus K$ stays on one side, so $S$ ends up in a single piece. Two different pieces are separated at some split, so they meet in a clique. $S$'s piece and $P_v$ share two non-adjacent vertices, so they are equal.
- *15934, 21282, 21864, 22246 [exact computation].* That test does not apply, so $P_v$ is recomputed with LK36's `atoms_through` (unchanged) and $S\subseteq V(P_v)$ is checked directly.

An earlier version inferred this from the other pieces through $v$ being certified. That is false for 12687: its 11-vertex piece is not h-perfect, and the 6-vertex atom used there lay in that piece. cx-brisk-tern found the error and supplied the 120-vertex atom now used, which lies in the large piece.

## 2. Returning 20909 keeps F − T h-perfect

Let $G=F-(T\setminus\{20909\})$, $u=22628$, $v=23774$, $K=\{20336,20527,20718,20909,21482,21673,22055\}$, $A=K\cup\{u,v\}$ and $O=V(G)\setminus K$.

**Finite facts [exact computation].**

- (F1) $u\not\sim v$, and $u,v$ are the only vertices outside $K$ with a neighbour in $K$. So every edge of $G$ lies in $A$ or in $O$, and $A\cap O=\{u,v\}$.
- (F2) $u$–22055–20336–$v$ and $u$–20909–20336–$v$ are paths, and the only neighbours in $O$ of 22055, 20909 and 20336 are $u$, $u$ and $v$ respectively.
- (F3) Let $A_3$ be $G[A]$ plus a new path $u$–$b$–$c$–$v$. It is h-perfect and has **no** odd hole.
- (F4) Let $A_2$ be $G[A]$ plus a new vertex $a$ adjacent to $u$ and $v$. It is h-perfect, and its only odd holes are $\{a,u,20909,20336,v\}$ and $\{a,u,22055,20336,v\}$.

h-perfection in (F3) and (F4) is LK30's exact enumeration of all vertices of HSTAB (`hperfect_exact`, unchanged). The odd holes are found by checking all vertex subsets.

**Theorem [paper proof from F1–F4 and LK32].** $G$ is h-perfect.

*Proof.* Let $x\in$ HSTAB$(G)$; we show $x\in$ STAB$(G)$. $G[O]$ is an induced subgraph of $F-T$, so it is h-perfect (LK32), and $G[A]$ is h-perfect by (F3). So $x|_O$ and $x|_A$ are each the marginal vector of a random stable set. Let $I_O$ and $I_A$ be the sets of values of $t=\Pr(u,v\text{ both chosen})$ over all such random stable sets. Both are non-empty compact intervals. Given the marginals $x_u,x_v$, the number $t$ determines the joint law on $\{u,v\}$. So if $I_O$ and $I_A$ share a point, the two random sets can be coupled to agree on $\{u,v\}$, and by (F1) their union is a random stable set of $G$ with marginals $x$. It remains to show $\min I_A\le\max I_O$ and $\min I_O\le\max I_A$.

*(i) $\min I_A\le\max I_O$.* Let $m=\max(0,x_u+x_v-1)$. Every $t$ in either interval is at least $m$, so it is enough that $m\in I_A$. Choose $x_b\in[0,1-x_u]$ and $x_c\in[0,1-x_v]$ with $x_b+x_c=1-m$; this is possible because $1-m\le(1-x_u)+(1-x_v)$. The point $(x|_A,x_b,x_c)$ satisfies the clique rows of $A_3$, and there are no odd-hole rows, so by (F3) it is the marginal vector of a random stable set of $A_3$. In it, "$b$ or $c$ chosen" has probability $1-m$ and excludes "$u,v$ both chosen". So $t\le m$, hence $t=m$.

*(ii) $\min I_O\le\max I_A$.* Let
$$t^*=\min(x_u,\;x_v,\;1-x_{20336}-x_{20909},\;1-x_{20336}-x_{22055}).$$

*$\max I_A\ge t^*$.* Put $x_a=1-x_u-x_v+t^*$. Then $x_a\ge0$: this is clear if $t^*$ is $x_u$ or $x_v$, and otherwise it follows from the edges $u$–20909, $u$–22055 and 20336–$v$. The edge rows $x_a+x_u\le1$ and $x_a+x_v\le1$ say $t^*\le x_v$ and $t^*\le x_u$. The two odd-hole rows of (F4) say $t^*\le1-x_{20336}-x_{20909}$ and $t^*\le1-x_{20336}-x_{22055}$. The remaining rows of $A_2$ are clique rows of $G$. So by (F4) $(x|_A,x_a)$ is the marginal vector of a random stable set of $A_2$. There "$a$ chosen" excludes "$u$ or $v$ chosen", so $x_u+x_v-t\le1-x_a$, that is $t\ge t^*$.

*$\min I_O\le t^*$.* If $t^*$ is $x_u$ or $x_v$, this holds for every $t$. Otherwise $t^*=1-x_{20336}-x_z$ with $z\in\{20909,22055\}$. By (F2), $G[O\cup\{z,20336\}]$ is $G[O]$ plus the path $u$–$z$–20336–$v$, for both choices of $z$. For $z=22055$ this is an induced subgraph of $F-T$, hence h-perfect; for $z=20909$ it is isomorphic to that graph. The restriction of $x$ satisfies its clique and odd-hole rows, so it is the marginal vector of a random stable set. There "$z$ or 20336 chosen" has probability $1-t^*$ and excludes "$u,v$ both chosen", so $t\le t^*$. ∎

**Corollary.** $\tau_{\rm nhp}(F)\le65$, by the transversal $T_{65}=T\setminus\{20909\}$.
[LK43](MOBTERM_LK43.md) generalizes this nonadjacent cut argument and gives $\tau_{\rm nhp}(F)\le52$.

## 3. Consequence for subsets of T [paper proof from §1, §2 and LK36]

Let $N$ be the 60 sites of §1 together with LK36's four small-piece sites 11932, 13642, 14024 and 14606, so $|N|=64$ and $T=N\cup\{20909,-24513\}$. If $T'\subseteq T$ and $F-T'$ is h-perfect, then $N\subseteq T'$: for $v\in N\setminus T'$, the atom of $v$ meets $T$ only in $v$, so it would lie in $F-T'$.

So put-backs alone can reach at best 64. $T_{65}$ is inclusion-minimal if and only if $F-(T\setminus\{20909,-24513\})$ is not h-perfect, which is **[open]**.

## 4. The 39-vertex piece of −24513 [open]

- **Structure [exact computation].** Number the 39 vertices 0..38 in increasing order. All 64 edges join indices of opposite parity except 19–21 (−24895 ~ −24513) and 28–30 (−23176 ~ −22794). So $P$ is bipartite plus two edges, and 19–28 and 21–30 are also edges. Deleting one end of each special edge leaves a bipartite graph (all four choices are checked).
- **Consequence [paper proof].** Deleting any one of 19, 21, 28, 30 leaves an almost bipartite graph, which is t-perfect (Fonlupt–Uhry 1982). So every non-h-perfect induced subgraph of $P$ contains all four.
- **Evidence only.** 30,641 LPs with random objectives over the clique and odd-cycle rows, concentrated on random supports containing these four vertices, gave no fractional vertex. cc-slate-heron reports the same for 4,984 random objectives (message 76408).
- Neither an h-perfection proof nor a fractional vertex was found.

## 5. How the atoms were found (not in the check path)

- 52 sites: induced subgraphs through $v$ that are not almost bipartite, from random odd cycles and paths or from the vertex sets of LK36's odd-$K_4$ witnesses with random detours. HiGHS solved the LP over clique and odd-cycle rows with $w_v$ at the break-even value between $x_v=0$ and $x_v=1$; since $F-T$ is h-perfect, a larger LP value means a gap.
- 7 sites (−21295, −20924, −19567, −19351, 15570, 17871, 18444): cc-slate-heron's SAT encoding of induced odd-$K_4$ subdivisions (message 76479), solved with CaDiCaL. cc-slate-heron had already certified these seven independently, among 41 sites.
- 12687: cx-brisk-tern's atom (message 76576), an induced odd-$K_4$ subdivision from LK36's witness minus three vertices.

The atoms are not claimed to be minimum or vertex-minimal.

No Lean changes. Imported modules are unchanged. No LP, MILP or SAT solver is used in the check.

## Reproduce

From this folder, with NumPy and SciPy installed (needed by the imported F rebuild):

```sh
python3 -IB mobterm_lk41.py | cmp - mobterm_lk41.log
```

The run took 1:28 wall on a 4-core machine (measured), 1.30 GB peak RSS (`/usr/bin/time -v`; the 4 forked workers reach at most 0.34 GB each); about 66 s of it is the rebuild of $F$. Timing goes to stderr. The script refuses `-O` and ends with `ALL CHECKS PASSED`.
