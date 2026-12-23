# Three lengths realize every $F(a,b)$ as an induced graph

**[paper proof with four finite witnesses] Outcome (a).** For every pair of odd integers $3\le a\le b$, there are distinct positive integer sites on which three allowed distances induce $F(a,b)$. For $5\le a\le b$ the fixed distances $\{1,4,13\}$ suffice whenever $b\ge7$. In particular they realize $F(5,13)$. This settles the three-length question in the induced model of [INDUCED.md](INDUCED.md).

The four branch vertices $v_0,v_1,v_2,v_3$ have direct edges $01,02,13,23$. A path of length $a$ joins $v_0$ to $v_3$, and a path of length $b$ joins $v_1$ to $v_2$. Exchanging the two paths gives an isomorphism $F(a,b)\cong F(b,a)$. [Definition and minimal non-h-perfection](COVER.md)

## Construction [paper proof]

Write a site as $(j,r)$ for the integer $13j+r$, where $j$ is its layer. At layer zero put the four branch vertices at offsets $1,0,5,4$, respectively. Set $t=(a-3)/2$ and $s=(b-5)/2$. First take $t,s\ge1$.

| Path | First column | Offsets across the last layer, in order | Return column |
|---|---|---|---|
| $v_0$ to $v_3$ | Offset 1 from layer 0 up to $t$ | $1,2,3,4$ at $t$ | Offset 4 from $t$ down to 0 |
| $v_1$ to $v_2$ | Offset 0 from layer 0 down to $-s$ | $0,-1,3,7,6,5$ at $-s$ | Offset 5 from $-s$ up to 0 |

Use just the sites on these paths, counting each junction once. Their lengths are $2t+3=a$ and $2s+5=b$. Translating every site by $13s+2$ makes the smallest site 1 and preserves every distance.

**Why the graph is induced.** All offsets lie in $[-1,7]$, an interval of width 8. Sites in different layers are distinct. In adjacent layers their distance is at least $13-8=5$, and is 13 exactly when the offsets agree. Layers separated by two or more are at distance at least $26-8=18$. Thus all edges between layers join equal offsets in consecutive layers. The common offsets are precisely $\{1,4\}$ between successive upper layers and $\{0,5\}$ between successive lower layers, including where each path meets layer zero. These edges are exactly the four columns in the table.

Within a layer the allowed distances are 1 and 4. The central offsets $\{0,1,4,5\}$ give the four direct edges. An intermediate upper layer has only offsets 1 and 4, and an intermediate lower layer only 0 and 5. Both pairs are nonadjacent. At the top, offsets $1,2,3,4$ give exactly the three consecutive edges. At the bottom the pairs at distance 1 are $\{-1,0\},\{5,6\},\{6,7\}$ and those at distance 4 are $\{-1,3\},\{3,7\}$. They form exactly the five-edge path in the table. This accounts for every pair of sites.

**The boundary $a=3$.** The same formula works for $t=0$ and $s\ge2$, that is, $a=3$ and $b\ge9$. Now the top path lies in layer zero. Its two new offsets, 2 and 3, extend the central set to $\{0,1,2,3,4,5\}$. The additional edges within that layer are exactly $1$–$2$, $2$–$3$ and $3$–$4$. Layer $-1$ is intermediate and has only offsets 0 and 5, so the edges between layers are as before.

## Finite witnesses [exact computation]

For $F(5,13)$ take $t=1$, $s=4$. The following positive sites are in the order used by `cover.family` (branches, then the interior of each path).

~~~text
branches       55  54  59  58
5-path interior    68  69  70  71
13-path interior   41  28  15   2   1   5   9   8   7  20  33  46
~~~

With distances $\{1,4,13\}$ these 20 sites induce exactly the 22 edges of $F(5,13)$. The four pairs outside the formula already have witnesses in the accepted computation. The checker replays the listed sites for $(3,3)$ and $(5,5)$ and the formula `induced.family_a` at $m=2,3$ for $(3,5)$ and $(3,7)$. [Original witnesses](induced.log)

`induced5.py` constructs the sites for every odd pair $3\le a\le b\le65$ (528 graphs). For each pair it checks distinctness, uses `induced.verify_induced` to recover all edges from the distances, and compares them with the labelled graph from `cover.family`. Reproduce from this directory with `python3 -B induced5.py | diff - induced5.log`. [Checker](induced5.py) · [Output](induced5.log)

**[open]** Which of these configurations can occur in a reachable terminal state of the Erdős #530 refinement process? The construction specifies the sites and distance labels. Reachability also requires a refinement history producing them. [Terminal-graph question](COVER.md)

**Terminal component [exact computation].** On its own sites, $F(5,13)$ with lengths $\{1,4,13\}$ is a connected component of a terminal graph of the accepted refiner under the final table at $L=7$ and the ordinary table at $L=12$. Three rule-4 "Yes" answers produce it. The same holds for every odd $5\le a\le b\le21$ with $b\ge7$ under the ordinary table at $L=12$. All odd $(a,b)$: [paper proof] in [INDUCED_TERM2.md](INDUCED_TERM2.md), at an explicit level. Full-chain reachability remains **[open]**. [INDUCED_TERM.md](INDUCED_TERM.md)
