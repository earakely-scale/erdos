# MOBTERM_LK44: 18617 and 19763 cannot be put back on the L = 11 host

Erdős #530, BOUND P9ci (t-659ec462ca). $H$ is [LK7](MOBTERM_LK7.md)'s host for $L=11$ and $T$ is the 19-site set of [LK33](MOBTERM_LK33.md), so $H-T$ is h-perfect. The task asks about the 43-vertex piece $P$ of $H-(T\setminus\{18617,19763\})$. [Script](mobterm_lk44.py) · [Log](mobterm_lk44.log)

Labels: **[paper proof]**, **[exact computation]**, **[evidence]**, **[open]**.

**Outcome (b) [exact computation + §1].**

- $P$ is not h-perfect.
- The single put-backs fail too: neither $H-(T\setminus\{18617\})$ (38-vertex piece) nor $H-(T\setminus\{19763\})$ (42-vertex piece) is h-perfect.
- More generally, if $T'\subseteq T$ and $H-T'$ is h-perfect, then $T'$ contains the eight sites 17853, 18426, 18617, 19190, 19763, 19954, 20527, 21291.

So this route does not give $\tau_{\rm nhp}(H)\le17$ or $18$. The bound stays $\tau_{\rm nhp}(H)\le19$. This is not a lower bound for $\tau_{\rm nhp}(H)$.

## 1. Why one small witness is enough [paper proof]

HSTAB$(G)$ is given by $x\ge0$, the clique rows and the rows $x(C)\le(|C|-1)/2$ of odd cycles. $G$ is h-perfect if HSTAB$(G)=$ STAB$(G)$. (Using only odd holes gives the same polytope, by splitting along chords; see [LK33 §2](MOBTERM_LK33.md).)

*A witness on $W$* is an induced subgraph $G[W]$ with an integer weight $w\ge0$ and a point $x\in$ HSTAB$(G[W])$ such that $w\cdot x>\alpha_w(G[W])$. Then $x\notin$ STAB$(G[W])$, so $G[W]$ is not h-perfect.

h-perfection passes to induced subgraphs. Extend $x\in$ HSTAB$(G[W])$ by 0 to $\bar x$ on $G$. A clique row of $G$ at $\bar x$ is a clique row of $G[W]$. For an odd hole $C$ of $G$ that is not inside $W$, $C\cap W$ induces disjoint paths with fewer than $|C|$ vertices. Their edge rows and single-vertex rows $x_v\le1$ give $\bar x(C)\le\sum\lceil n_i/2\rceil$, where the paths have $n_i$ vertices and at least one vertex of $C$ lies between consecutive paths. So $\bar x(C)\le\sum(n_i+1)/2\le|C|/2$. The left bound $\sum\lceil n_i/2\rceil$ is an integer and $|C|$ is odd, so it is at most $(|C|-1)/2$. Hence $\bar x\in$ HSTAB$(G)$. If $G$ is h-perfect, $\bar x$ is a convex combination of stable sets of $G$, all inside $W$, so $x\in$ STAB$(G[W])$.

Hence if $W\cap T=\{t\}$ and $W$ carries a witness, no $T'\subseteq T\setminus\{t\}$ has $H-T'$ h-perfect, because $W\subseteq V(H-T')$.

## 2. The two witnesses for P [exact computation]

Both are odd $K_4$ subdivisions, induced in $H$. The point is $x=1/3$, except $2/3$ where stated. The weight is $w=1$, except $2$ where stated.

| | $W_1$ (returns 18617) | $W_2$ (returns 19763) |
|---|---|---|
| Sites, edges | 11, 13 | 13, 15 |
| Branch sites | 16898, 17280, 18235, 18617 | 20718, 21100, 22055, 22437 |
| Direct edges | 18617–16898, 18617–18235 | 20718–21100, 20718–22437 |
| Longer paths | 18617–18999–17280 | 20718–20336–22055 |
| | 16898–17089–17280 | 22055–22246–22437 |
| | 16898–16707–16516–18235 | 21100–22819–22628–22437 |
| | 17280–17471–17662–18044–18235 | 21100–19381–19763–21482–21673–21864–22055 |
| Face lengths | 5, 5, 7, 9 | 5, 5, 9, 11 |
| $x=2/3$ at | 16516, 17280, 18044 | 19381, 21673, 22055, 22628 |
| $w=2$ at | 17280 | 22055 |
| $\alpha_w$ and $w\cdot x$ | $5<16/3$ | $6<19/3$ |

$W_1$ avoids 19763, $W_2$ avoids 18617, and both lie in $P$. So all three questions of the task are settled at once.

## 3. Six more sites of T [exact computation]

The same kind of witness exists for 17853, 18426, 19190, 19954, 20527 and 21291, on 8 to 11 sites each. The log lists sizes, $\alpha_w$ and $w\cdot x$; the points and weights are in `WITNESS`.

**[open]** The other eleven sites of $T$: 12696, 14415, 16134, 19372, 19390, 19563, 19581, 23010, 24729, 26448, 28167. A short search in balls of at most 60 vertices around each found no witness. That says little, because the relevant odd cycles may be longer. If all eleven had witnesses, $T$ would be inclusion-minimal.

**[open]** Exchanges that return some of the eight sites and delete sites outside $T$. [LK40](MOBTERM_LK40.md) excludes some of them for split-and-apex certificates only.

## 4. How the witnesses were found

This section is not part of the proof. For a vertex $v$ whose neighbours are pairwise non-adjacent, contracting $v\cup N(v)$ to one vertex $z$ preserves t-perfection (Gerards–Shepherd's t-contraction). $P$ has no $K_4$, so for $P$ h-perfect and t-perfect are the same, and $K_4$ is not t-perfect. A random search over vertex deletions and t-contractions reached $K_4$ from both smaller pieces within seconds. The point $(1/3,1/3,1/3,1/3)$ lifts back step by step: give each site of $N(v)$ the value $x_z$, and $v$ the value $1-x_z$. The support was then reduced greedily, with a floating-point LP proposing the weights. The script checks the rounded integer data only.

The creator's probe of about 5,000 random-weight LPs on $P$ found no violated weight [evidence]. The witnesses show that such a probe can miss small obstructions.

## 5. What the script checks

- It rebuilds $H$ with `lk7.build()` and $T$ from LK33's data.
- For each witness: $W\cap T=\{t\}$; $G[W]$ is the full induced subgraph and has no $K_4$; $3x$ satisfies every clique and odd-cycle row, enumerated by LK30's `hstab_rows`, and again by shortest odd closed walks; $\alpha_w$ by listing all stable sets, and again by a recursion; $w\cdot x>\alpha_w$. All integer arithmetic.
- It recomputes the three pieces with LK36's `atoms_through` and checks that they contain the witnesses.
- Controls: raising any coordinate of the $W_1$ point by $1/3$ is rejected, and one point inside and one outside HSTAB$(C_5)$ are told apart.

No LP, MILP or SAT solver is called. Imported modules and Lean files are unchanged.

## Reproduce

From this folder, with NumPy and SciPy installed for the unchanged imports:

```sh
python3 -IB mobterm_lk44.py | cmp - mobterm_lk44.log
```

The run took 46 s wall with 94,824 KiB peak RSS (`/usr/bin/time -v`), mostly the rebuild of $H$. Timing goes to stderr. The script refuses `-O`.
