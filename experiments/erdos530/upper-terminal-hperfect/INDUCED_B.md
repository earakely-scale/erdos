# Two sums and two lengths induce every odd subdivision in the family F(a,b)

**[paper proof]** For every odd pair $5\le a\le b$, there are distinct positive integer sites on which two sums and two lengths induce $F(a,b)$. The graph has four branch edges $01,02,13,23$, a path of length $a$ from $v_0$ to $v_3$, and a path of length $b$ from $v_1$ to $v_2$. The construction extends the accepted $B_m$ placement, which covers $a=3$. The spacing between successive multiples on the long path becomes $a$, so the short path fits across the gap between the two sums. [Definition of the family](COVER.md) · [Boundary construction](INDUCED.md)

## Placement [paper proof]

Write $b=2m+1$, so $m\ge2$. Set $C=2ma+2$, $s=C+(m+1)a$ and $d=ma+2$. Take sums $s,s+a$ and lengths $1,d$. Write $L_i=ia$ for $1\le i\le m+1$ and $H_j=C+ja$ for $0\le j\le m$. Place the branches in order at $(H_0,L_{m+1},L_m,H_1)$.

- The short path uses all the consecutive integers from $H_0=C$ through $H_1=C+a$.
- The long path starts at $L_{m+1}$, goes through $a-2,a-1$ to $L_1$, then follows $L_i,H_{m+1-i},L_{i+1}$ for $i=1,\ldots,m-1$. It ends at $L_m$ after $3+2(m-1)=b$ edges.

The low sites are $a-2,a-1,L_1,\ldots,L_{m+1}$ in increasing order. The high sites are the interval $[C,C+a]$ of integers followed by $H_2,\ldots,H_m$. The gap from $L_{m+1}$ to $C$ is $(m-1)a+2$, so these lists give distinct positive sites. We can now enumerate every adjacent pair directly from the labels.

## All edges [paper proof]

**Length 1.** The low sites give exactly the two steps from $a-2$ through $a-1$ to $L_1=a$. The high sites give the entire short path. All remaining gaps between successive sites are at least $a$.

**Length $d$.** Adding $d$ to $a-2$ gives $L_{m+1}$, the first edge of the long path. Adding it to $a-1$ gives $L_{m+1}+1$ in the gap below $C$. For $1\le i<m$, $L_i+d$ also lies strictly in that gap, since $L_1+d=L_{m+1}+2$ and $L_{m-1}+d=C-a$. The remaining two images are $L_m+d=H_0$ and $L_{m+1}+d=H_1$, giving the branch edges $02$ and $13$. The high sites span only $ma<d$, so this exhausts the length.

**Sums $s,s+a$.** Two low sites sum to at most $2(m+1)a<s$. Two high sites sum to at least $2C>s+a$, including at $m=2$. In a mixed pair, $a-2$ or $a-1$ plus an interval site is at most $C+2a-1<s$. Adding either of these two low sites to any $H_j$ misses both sums modulo $a$, since $H_j,s,s+a$ are all congruent to $C$.

It remains to pair $L_i$ with a high site. Its partner must be congruent to $C$ modulo $a$, so it must be one of the $H_j$, including the two interval endpoints. The sum is allowed exactly when $i+j=m+1$ or $i+j=m+2$.

| High site | Low partners | Edges |
|---|---|---|
| $H_0$ | $L_{m+1}$ | Branch edge $01$ |
| $H_1$ | $L_m,L_{m+1}$ | Branch edges $23,13$ |
| $H_j$, $2\le j\le m$ | $L_{m+1-j},L_{m+2-j}$ | Two successive edges of the long path |

The union gives both prescribed paths and all four branch edges. Edge $13$ has both a length label and a sum label, which yields one edge in the induced simple graph. This proves the universal claim.

## Replay [exact computation]

For $F(5,15)$ the two sums are $112,117$ and the lengths are $1,37$. The checker recovers its 24 labelled edges on 22 sites. It does the same full edge-set comparison for all 496 odd pairs $5\le a\le b\le65$, including every requested pair with $a+b+2\le40$. For $a=3$ it also compares the sites and labels to the accepted $B_m$ formula at all 32 odd values $3\le b\le65$. From this directory run `python3 -B induced_b.py | cmp - induced_b.log`. [Checker](induced_b.py) · [Replay log](induced_b.log)

**[open]** Producing these sites and labels in a reachable terminal state of the Erdős #530 refinement process requires a refinement history. The induced placement settles the two-pair question in the graph model. [Terminal-state question](INDUCED5.md)

**Terminal component [exact computation].** On its own sites, $F(5,15)$ is a connected component of a terminal graph of the accepted refiner under the final table at $L=7$ and the ordinary table at $L=12$. Four rule-4 "Yes" answers produce it, and nothing is removed. The same holds for every odd $5\le a\le b\le21$ under the ordinary table at $L=12$. All odd $(a,b)$: [paper proof] in [INDUCED_TERM2.md](INDUCED_TERM2.md), at an explicit level. Reachability from $[1,M]$ remains **[open]**. [INDUCED_TERM.md](INDUCED_TERM.md)
