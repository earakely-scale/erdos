# Exact fractional covers of the five- and seven-row Möbius hosts

**[paper proof + exact computation]** The fractional cover number for non-h-perfect induced subgraphs is $7/4$ on EP2's five-row host and $267/112$ on its seven-row host. Both equalities come from a cover on the original grid vertices and a packing on the full routed graph. The same values hold on the corresponding MOBTERM terminal instances. [FRACCOVER §1](FRACCOVER.md) · [MOBTERM §§2, 4](MOBTERM.md)

| EP2 host | Sites | Previous interval | Exact value | Certified witnesses of positive weight |
|---|---:|---:|---:|---:|
| $M(5,5)$ subdivision | 487 | $[8/5,5/2]$ | $7/4$ | 30 |
| $M(7,7)$ subdivision | 989 | $[109/49,7/2]$ | $267/112$ | 77 |

## 1. A cover on the grid vertices

Write $H=M(k,k)$ for the grid with the twisted closure and $G$ for its searched subdivision from `ep2.embed_mobius(k,k,9,5,5,30,5)`. A fractional cover gives each site a nonnegative weight and charges at least one to the vertex set of every non-h-perfect induced subgraph. Give the image of grid vertex $(r,c)$ weight $w_d/D$, where $d=\min(r,k-1-r)$ is its row's distance from the boundary. Give every route interior weight zero.

| $k$ | Integer weights $w_0,w_1,\ldots$ | $D$ | Total weight |
|---|---|---:|---:|
| 5 | $3,5,5$ | 60 | $(10\cdot3+15\cdot5)/60=7/4$ |
| 7 | $25,35,49,49$ | 784 | $(14\cdot25+14\cdot35+21\cdot49)/784=267/112$ |

**[paper proof]** Every non-h-perfect induced subgraph of $G$ contains a subdivision of $K_4$ in which all four triangle images, called faces below, have odd length. This uses the triangle-free case of t-perfection and the Gerards–Shepherd implication that a graph with no odd-$K_4$ subdivision is t-perfect. Each branch vertex has degree three in the subdivision, while each route interior has degree two in $G$. Thus every route used by the subdivision is used whole. Suppressing its route interiors gives a subdivision $K$ of $K_4$ in $H$. Every routed edge has odd length, so all four faces of $K$ are odd. It suffices to show $w(K)\ge D$, where $w$ denotes the sum of the integer weights on grid vertices. The checker verifies the embedding, the odd lengths and triangle-freeness on each host. [FRACCOVER §2, steps 1–3](FRACCOVER.md) · [MOBTERM_TAU §2, cited theorem and Lemma 4](MOBTERM_TAU.md)

### A short face and three paths

**[paper proof]** Suppose $w(K)\le D-1$. Each of the four branch vertices lies on three faces, and every other vertex of $K$ lies on two. Hence at least one odd face $C$ has cost at most

$$
L=\left\lfloor\frac{2(D-1)+4\max_d w_d}{4}\right\rfloor.
$$

Write this simple cycle as $(c_0,\ldots,c_{s-1})$. The rest of $K$ consists of three paths from the fourth branch vertex $h\notin C$ to distinct contacts $c_i,c_j,c_t$ with $i<j<t$. The paths are internally disjoint and avoid $C$ before their contacts. If their lengths are $p_i,p_j,p_t$, the faces on the first two arcs of $C$ have lengths $p_i+(j-i)+p_j$ and $p_j+(t-j)+p_t$. Since both are odd, the three signatures $p_a+a\pmod2$ alternate as $b,1-b,b$. The third arc is consistent because $s$ is odd.

For each contact $c_a$, let $d_a(h,b)$ be the minimum arrival cost of a walk from $c_a$ to $h$ with length congruent to $b+a\pmod2$, avoiding every vertex of $C$ after departure. An arrival at $v$ costs $w(v)$, so the starting contact is free and the last arrival at $h$ is charged. Each genuine path costs at least its corresponding minimum. The three genuine paths meet only at $h$ outside $C$, so

$$
w(K)\ \ge\ w(C)+d_i(h,b)+d_j(h,1-b)+d_t(h,b)-2w(h).
$$

The subtraction counts $h$ once. The three minima may come from overlapping walks, which still give the displayed lower bound by comparison with the three genuine paths separately.

**[exact computation]** The checker lists every simple odd cycle of cost at most $L$ in $H$, starting at its least vertex and taking the orientation with the smaller second vertex. Positive weights allow the search to stop extending a path as soon as its cost exceeds $L$. For each cycle and contact, Dijkstra's algorithm uses states (vertex, length parity), toggles parity at each edge and forbids re-entry to $C$. It checks every outside $h$, every ordered-by-position triple $i<j<t$ and both $b$. An unreachable parity state cannot represent an arm. All finite costs and comparisons are integers. [Checker](fraccover2.py) · [Run log](fraccover2.log)

| $k$ | Cutoff $L$ | Simple odd cycles within cutoff | Pairs $(C,h)$ | Minimum finite right-hand side | Required $D$ |
|---|---:|---:|---:|---:|---:|
| 5 | 34 | 11 | 180 | 60 | 60 |
| 7 | 440 | 99 | 3,598 | 784 | 784 |

Thus a violating $K$ would have a face on the list but would cost at least $D$. This proves coverage for every non-h-perfect induced subgraph.

## 2. Matching fractional packings

**[paper proof]** Any family of certified non-h-perfect induced subgraphs with nonnegative masses and total mass at most one through each site gives a lower bound. Multiply each witness's cover constraint by its mass and sum. The packing total is at most the sum of site weights times site loads, hence at most the cover total.

Use the following two kinds of grid subgraph and lift each edge to its entire EP2 route.

- For each $a<\lfloor k/2\rfloor$, take the loop through rows $a$ and $k-1-a$, including their two closures. Add the two vertical segments between these rows in any two distinct columns. This gives $\binom{k}{2}$ members per row pair. [EP3 §3](EP3.md)
- Call the middle row $M$, the row immediately above it $U$, and the row immediately below it $B$. A subscript is a column. Use the face $U_0,M_0,B_0,B_1,\ldots,B_{k-1},U_0$. Join $M_1$ to this face by the three paths $(M_1,U_1,U_0)$, $(M_1,M_2,\ldots,M_{k-1},M_0)$ and $(M_1,B_1)$. Use all $2k$ horizontal translates, continuing an edge across the seam by reflecting the row. The translations act on $H$ before lifting.

The layer counts explain the cover weights in §1. Put $m=\lfloor k/2\rfloor$. A column member at row $a$ uses $2k$ vertices in layer $a$, four in each layer $a<d<m$, and two in the middle layer. The central member uses $k+2$ in layer $m-1$ and $k$ in layer $m$. Requiring each of these profiles to have cover weight one gives the two rows of §1.

Divide each family mass equally among its members. Horizontal translation is transitive on each layer, so the load on a grid vertex is the weighted layer count divided by the size of that layer. For example, at $k=5$ the middle row has $2(1)+2(1/4)+5(1/2)=5$ units of total load on five vertices. A route interior can only be used by a witness using both endpoints.

| $k$ | Column-family masses in order $a=0,1,\ldots$ | Mass on central translates | Sum |
|---|---|---:|---:|
| 5 | $1,\ 1/4$ | $1/2$ | $7/4$ |
| 7 | $1,\ 5/7,\ 25/112$ | $25/56$ | $267/112$ |

**[exact computation]** On the induced site set of each of the 30 and 77 witnesses, `ep3.check_atom_full` checks its odd holes, a feasible point $x$ of the h-perfect relaxation and an integer objective $q$ with $q\cdot x=\alpha_q+1$, where $\alpha_q$ is the exact maximum over stable sets. The checker sums the rational masses at every host site, including every route interior. Each grid vertex has load one and no site exceeds one. These lower bounds meet the covers in §1. [EP3 certificate](EP3.md) · [Run log](fraccover2.log)

**[paper proof]** The MOBTERM instances add only disjoint edges and an isolated vertex to $G$. The cover extends by zero because the connected odd-$K_4$ required in §1 must lie in $G$. The packing uses induced subgraphs of $G$ and carries over directly. Since $\nu_{\rm nhp}=1$, the seven-row instance forces $c^*\ge267/112$ in any terminal inequality $\tau^*_{\rm nhp}\le c^*\nu_{\rm nhp}$. The exact value for the nine-row EP2 host is $4889/1620$ [paper proof + exact computation, [FRACCOVER3](FRACCOVER3.md)], which also gives a conjectured closed form in $k$. [MOBTERM §4](MOBTERM.md) · [FRACCOVER §4](FRACCOVER.md)

For the parent Sidon problem, Phal–Gemini give a strict upper coefficient below one. Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ found in the offline references is the October 2026 sidon-palomar report, followed by Park's proof. The two finite fractional covers above concern the graph obstruction in the terminal approach. [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/Erdos530.lean) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)

## Reproduce

From `experiments/erdos530/upper-terminal-hperfect`, with EP3's existing Python dependencies, run

```sh
python3 -IB fraccover2.py > /tmp/fraccover2.log
cmp /tmp/fraccover2.log fraccover2.log
```

The recorded run took 10 seconds and 77,868 KiB peak RSS. The replay uses the displayed rational weights directly.
