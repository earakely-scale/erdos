# Rectangular Möbius hosts: the fractional and integral deletion numbers

Erdős #530, BOUND P9ch (t-0ac5e1aa2d). Follow-up to [FRACCOVER5](FRACCOVER5.md), [FRACCOVER7](FRACCOVER7.md) and [MOBTERM_TAU9](MOBTERM_TAU9.md). [Script](fraccover10.py) · [Run log](fraccover10.log)

Labels: **[paper proof]**, **[exact computation]**, **[conditional]**, **[open]**.

**Setting.** $h,k\ge3$ are odd and $n=(h-1)/2$. $M(h,k)$ has sites $(r,c)$, $0\le r<h$, $0\le c<k$, the grid edges and the closures $(r,k-1)(h-1-r,0)$. $G$ is any graph that is an induced subdivision of $M(h,k)$ in which every edge is routed by an odd path of length at least $3$. So $G$ is triangle-free. Put
$$
c(h,k)=\frac k2-\frac{k^2}{2(k+1)}\Big(\frac{k-2}{k}\Big)^{n}.
$$

**Results.**

1. **Fractional.** $c(h,k)\le\tau^*_{\rm nhp}(G)\le k/2$ for all odd $h,k\ge3$ **[paper proof]**. So $\tau^*_{\rm nhp}\to k/2$ as $h\to\infty$ with $k$ fixed. Equality $\tau^*_{\rm nhp}(G)=c(h,k)$ holds whenever the cover inequality $L(h,k)$ of FRACCOVER7 holds. That is known for the cases listed in §1. For all odd $h\ge3$, $k\ge5$ it is **[conditional]** on FRACCOVER9 (t-7800476cf1, in review when this was written).
2. **$k=3$ is different.** $L(h,3)$ is false for every odd $h\ge5$, and $c(h,3)<\tau^*_{\rm nhp}(G)\le3/2$ there **[paper proof]**. For $h=5$ the value is $18/13$, not $c(5,3)=11/8$ **[exact computation]**.
3. **Integral.** $\tau_{\rm nhp}(G)=\min(h,k)-1$ for all odd $h,k\ge3$ **[paper proof]**.
4. **Existence.** Such a $G$ exists for all odd $h,k\ge3$, as an induced subgraph of EP4's square host **[paper proof]** (§4).

## 1. Fractional value

The layer of $(r,c)$ is $d=\min(r,h-1-r)$. Layers $d<n$ have $2k$ sites and layer $n$ has $k$. Let
$$
w_d=(k-2)^{n-1-d}k^d\ (d<n),\qquad w_n=w_{n-1},\qquad D=(2k+2)k^{n-1}.
$$
The strip shift $(r,c)\mapsto(r,c+1)$, $(r,k-1)\mapsto(h-1-r,0)$ is an automorphism of $M(h,k)$ and is transitive on every layer.

**Parity.** Colour $(r,c)$ by $r+c\bmod2$. Grid edges change the colour. A closure keeps it, because $(r+k-1)-(h-1-r)$ is even for odd $h,k$. So a cycle is odd exactly when it has an odd number of closures. This needs only that $h$ and $k$ are odd.

**The witnesses [paper proof].**

- *Column member $(a;c_1<c_2)$, $0\le a<n$.* Take the $2k$-cycle on rows $a$ and $h-1-a$ with its two closures, and columns $c_1,c_2$ between these rows. The ends of the two columns are at positions $c_1,c_2,c_1+k,c_2+k$ of the cycle, so they alternate and we get a $K_4$ subdivision. Each face is one column plus one of the two arcs between its ends. Each such arc has exactly one closure, so all four faces are odd.
- *Central translate.* Write $U,M,B$ for rows $n-1,n,n+1$. The face is $U_0M_0B_0B_1\cdots B_{k-1}U_0$, of length $k+2$. The hub is $M_1$, with arms $M_1U_1U_0$, $M_1M_2\cdots M_{k-1}M_0$ and $M_1B_1$. The only closures used are $B_{k-1}U_0$ on the face and $M_{k-1}M_0$ on the second arm. The face through $U_0,M_0$ and the hub contains only the closure $M_{k-1}M_0$. The face through $M_0,B_1$ and the hub also contains only that one. The face through $B_1,U_0$ and the hub contains only $B_{k-1}U_0$. So all four faces are odd. Take all $2k$ shifts.

These are odd-$K_4$ subdivisions of $M(h,k)$ for every odd $h,k\ge3$. Replace each edge by its route. Routes are odd, so the faces stay odd. $G$ is induced, so the induced subgraph on the lifted sites is exactly the lifted subdivision. It is triangle-free and all six of its paths have length at least $3$. The exception in [EP3C](EP3C.md) needs two paths of length $1$, so EP3C §2 applies and the lifted witness is not h-perfect. Nothing here uses $h=k$.

**Lower bound [paper proof].** This is FRACCOVER5 §1 with $n$ in place of $m$. Let $q=(k-2)/k$. Give column family $a<n-1$ the mass $q^a$. With $r=k-2\sum_{a<n-1}q^a=kq^{\,n-1}>0$, give family $n-1$ the mass $r/(2(k+1))$ and the central translates $r/(k+1)$. Split each mass equally within its family. Both kinds of family have constant load on each layer.

- A column member has $2k$ sites in layer $a$, four in each layer strictly between $a$ and $n$, and two in layer $n$. A central translate has $k+2$ sites in layer $n-1$ and $k$ in layer $n$.
- *Layer $a<n-1$:* the load is $q^a+\frac2k\sum_{b<a}q^b=1$.
- *Layer $n-1$:* with $s=\sum_{a<n-1}q^a$, the load is $\frac1{2k}\big(4s+r\frac{k}{k+1}+r\frac{k+2}{k+1}\big)=\frac{4s+2r}{2k}=1$.
- *Layer $n$:* the load is $\frac1k\big(2s+\frac{r}{k+1}+\frac{kr}{k+1}\big)=\frac{2s+r}{k}=1$.

A witness that uses a route interior also uses both ends of that route, so loads there are at most $1$. The total is $s+\frac{3r}{2(k+1)}=\frac k2-\frac r2\cdot\frac{k-2}{k+1}=c(h,k)$. Hence $\tau^*_{\rm nhp}(G)\ge c(h,k)$ for all odd $h,k\ge3$.

**Upper bound $k/2$ [paper proof].** Give each of the $k$ middle-row sites weight $\frac12$. By [FRACCOVER2 §1](FRACCOVER2.md) every non-h-perfect induced subgraph of $G$ contains the lift of an odd-$K_4$ subdivision $K$ of $M(h,k)$. (That argument uses only that $G$ is triangle-free, induced and oddly routed.) We need $K$ to have at least two middle-row sites. Removing the middle row leaves a bipartite graph: reverse the colour on rows below the middle; every remaining closure joins the upper half to the lower half, so it now changes colour. So every odd cycle meets the middle row. If $K$ met it in at most one site $v$, all four faces would contain $v$. But a branch site lies on three faces and any other site of $K$ on two. $\square$

**Upper bound $c(h,k)$.** Give site $x$ of layer $d$ weight $w_d/D$. By the same reduction this is a cover if and only if

> **$L(h,k)$:** every odd-$K_4$ subdivision $K$ of $M(h,k)$ has $\sum_{x\in K}w_{d(x)}\ge D$.

Each witness above has weight exactly $D$ (FRACCOVER5 §1's sum, with $n$ for $m$). Summing weight times load over the sites gives $\sum_xw_{d(x)}=D\,c(h,k)$, so the cover has total $c(h,k)$. Thus $L(h,k)$ gives $\tau^*_{\rm nhp}(G)=c(h,k)$. Accepted cases of $L(h,k)$:

| $(h,k)$ | source |
|---|---|
| $h=3$, all odd $k\ge3$ | FRACCOVER7 §2 [paper proof] |
| $h=5$, all odd $k\ge5$ | FRACCOVER8 [paper proof] |
| odd $3\le h\le k\le13$ | FRACCOVER7 §4 [exact computation] |

**[conditional]** FRACCOVER9 proves $L(h,k)$ for all odd $h\ge3$, $k\ge5$, with no condition $h\le k$. Once it is accepted, $\tau^*_{\rm nhp}(G)=c(h,k)$ for all odd $h\ge3$ and $k\ge5$.

## 2. Three columns

**$L(h,3)$ fails for every odd $h\ge5$ [paper proof].** For $k=3$, $w_d=3^d$ for $d<n$, $w_n=3^{n-1}$ and $D=8\cdot3^{n-1}$. Number the middle five rows $0,\dots,4$ and take the subdivision $K_0$ whose

- face is the middle row, the triangle $(2,0),(2,1),(2,2)$;
- hub is $(0,0)$;
- arms are $(0,0),(1,0),(2,0)$, then $(0,0),(0,1),(0,2),(1,2),(2,2)$, then $(0,0),(4,2),(4,1),(3,1),(2,1)$.

The arms meet only at the hub and have lengths $2,4,4$. The middle row is an odd cycle, and each other face has length (even) $+$ (even) $+1$. So all four faces are odd. $K_0$ has 5, 3, 3 sites in the layers of rows $0$, $1$, $2$, so its weight is $3^{n-2}(5+9+9)=23\cdot3^{n-2}$, less than $D=24\cdot3^{n-2}$. $\square$

**The formula also fails [paper proof].** *For odd $h\ge5$, $\tau^*_{\rm nhp}(G)>c(h,3)$.* Suppose a cover $y$ of total $c(h,3)$ exists. First move the weight of each route interior to one end of its route. The total is unchanged, and every lifted odd-$K_4$ subdivision still has weight at least $1$, since a subdivision that uses a route interior uses both ends. Averaging over the shifts of $M(h,3)$ makes $y$ constant on layers. The lifted subdivisions still have weight at least $1$, since the shift permutes the subdivisions of $M(h,3)$. The packing of §1 has the same total and positive mass on every witness, so by complementary slackness every witness has $y$-weight exactly $1$. The profiles of family $n-1$ and of the central translates give
$$
6y_{n-1}+2y_n=1,\qquad 5y_{n-1}+3y_n=1,
$$
which has determinant $8$. Then family $a=n-2,\dots,0$ determines $y_a$ in turn. So $y=w/D$. But $K_0$ has weight $23/24$ under it, a contradiction. $\square$

**The value at $h=5$ [exact computation].** On $M(5,3)$ take weights $\frac1{26},\frac3{26},\frac4{26}$ on layers $0,1,2$. The script enumerates all 7,284 odd-$K_4$ subdivisions of $M(5,3)$, and the least weight is $1$. For the packing, spread mass $\frac6{26}$ over the shifts of $K_0$, $\frac{21}{26}$ over those of the column member $(0;0,1)$, and $\frac9{26}$ over those of $(1;0,1)$. Every site has load $1$. Both totals are $18/13$, so $\tau^*_{\rm nhp}(G)=18/13$ for every $G$ over $M(5,3)$.

At $(3,3)$ the value is $c(3,3)=9/8$ (FRACCOVER, FRACCOVER7). **[open]** The exact value for $k=3$ and odd $h\ge7$. By the above it lies in $(c(h,3),3/2]$.

## 3. Integral value [paper proof]

**Theorem.** $\tau_{\rm nhp}(G)=\min(h,k)-1$ for all odd $h,k\ge3$.

**Upper bound.** Every odd cycle of $M(h,k)$ uses a closure, and by §1 it also meets the middle row. So one interior site of each of the $h$ closure routes, or the $k$ middle-row sites, form an odd cycle transversal of $G$. Since $G$ is triangle-free, [MOBTERM_TAU §4](MOBTERM_TAU.md) gives $\tau_{\rm nhp}\le{\rm oct}-1\le\min(h,k)-1$.

**Lower bound on the grid.** Let $m=\min(h,k)$. *For every set $T$ of at most $m-2$ sites, $M(h,k)-T$ contains an odd-$K_4$ subdivision.* For $h=k$ this is Theorem (M) of [MOBTERM_TAU9](MOBTERM_TAU9.md), which holds for every odd $m\ge3$.

- *$h>k$.* The middle $k$ rows induce $M(k,k)$: the closure $(r,k-1)(h-1-r,0)$ joins mirror rows of the middle block as well. Apply (M) to $T$ restricted to these rows.
- *$h<k$.* Keep columns $0,\dots,h-1$ with all their edges. Replace the closure at $(r,h-1)$ by the path
$$
(r,h-1),(r,h),\dots,(r,k-1),(h-1-r,0),
$$
  which has $k-h+1$ edges, an odd number. For different $r$ these paths are disjoint. So this is a subdivision of $M(h,h)$ inside $M(h,k)$, and corresponding cycles have the same parity. Map $T$ to a set $T'$ of sites of $M(h,h)$: a site in a column $c<h$ goes to itself, and a site $(r,c)$ with $c\ge h$ goes to $(r,h-1)$. Then $|T'|\le|T|\le h-2$, so (M) gives an odd-$K_4$ subdivision of $M(h,h)-T'$. It avoids $(r,h-1)$ whenever $T$ has a site on the path starting there, so it does not use that path. Its image in $M(h,k)$ therefore avoids $T$.

So the case $h<k$ needs no new idea beyond (M).

**Lifting to $G$.** Let $W$ be a set of at most $m-2$ sites of $G$. Let $T$ contain every grid site of $W$ and one end of each route that has an interior site in $W$. Then $|T|\le m-2$. The lift of the odd $K_4$ found in $M(h,k)-T$ avoids $W$, and it is not h-perfect by §1. Hence $\tau_{\rm nhp}(G)\ge m-1$. $\square$

**Remarks.** MOBTERM_TAU §4's example $M(9,3)$ has $\tau_{\rm nhp}=2$. For fixed $k\ge5$ and $h\ge k$ the integral number is $k-1$ while the fractional one is at most $k/2$.

## 4. Hosts for all $h$ and $k$ [paper proof]

[EP4](EP4.md) builds, for each odd $N\ge3$, an induced subdivision $G[X]$ of $M(N,N)$ in the two-pair host with sums $\{0,5\}$ and lengths $\{1,13N\}$. All its routes are odd and of length at least $5$. No construction for $h\ne k$ and all $h,k$ was recorded before; EP2's router was run on individual rectangles, for example $M(9,3)$. For $h\ne k$ let $N=\max(h,k)$ and take a subset $X'\subset X$:

- *$h<k$:* the sites and routes of the middle $h$ rows of $M(k,k)$. These rows induce $M(h,k)$.
- *$h>k$:* in $M(h,h)$, the routes of columns $0,\dots,k-1$ between consecutive rows, and all row and closure routes. As in §3 with the roles exchanged, the closure of $M(h,k)$ at row $r$ becomes the path $(r,k-1),\dots,(r,h-1),(h-1-r,0)$ with $h-k+1$ edges. It is a chain of an odd number of odd routes, so it is odd.

A route that is not kept has interior sites, and none of them is in $X'$. So $G[X']$ has exactly the kept route edges. It is an induced subdivision of $M(h,k)$ with odd routes of length at least $5$, and results 1–3 apply.

This says that the graphs exist in the two-pair host. **[open]** Whether they are terminal graphs of the refinement process is a separate question and is not claimed.

## 5. What the script checks [exact computation]

No solver is used. All arithmetic is in integers or `Fraction`.

- **Packing (§1).** For odd $3\le h\le15$ and $3\le k\le13$: every column member and central translate passes `ep2.verify_k4` (subdivision, edges of $M(h,k)$, four odd faces) and has weight exactly $D$. Every site has load exactly $1$. The total and the cover total both equal $c(h,k)<k/2$.
- **Integral (§3).** For $(h,k)=(3,5),(3,7),(3,9),(5,7),(5,9),(5,11),(5,3),(7,3),(9,3),(7,5),(9,5)$: for **every** set $T$ of $\min(h,k)-2$ sites it forms $T'$ as in the proof, picks an odd $K_4$ of the small square grid avoiding $T'$, and checks that its image avoids $T$. Every image passes `verify_k4`. The small $K_4$s come from a seeded random pool. The script checks that the pool misses every $(m-2)$-set of $M(m,m)$, for $m=3,5$, so this part does not rely on MOBTERM_TAU9.
- **Transversals (§§1, 3).** Removing the closures, or the middle row, leaves a bipartite graph for odd $3\le h,k\le15$.
- **Hosts (§4).** For all odd $h\ne k$ with $3\le h,k\le9$: the edges of $G[X']$ recomputed from the host rule (`ep4.fast_check`) are exactly the route edges, and all routes are odd and of length at least $5$. On each host one column member per family and one central translate are certified non-h-perfect by `ep3.check_atom_full`. This is a sample of the witnesses.
- **Three columns (§2).** $K_0$ for odd $5\le h\le15$, and the enumeration, cover and packing on $M(5,3)$. As a control, the same enumerator finds 1,800 odd-$K_4$ subdivisions on $M(3,5)$, the count cx-brisk-tern obtained separately in the review of FRACCOVER9.

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB fraccover10.py | cmp - fraccover10.log
```

Measured: 16 s wall on 4 workers (30 s CPU, host load about 13), peak RSS 64,512 KiB (GNU time, largest process). Timings go to stderr. Assertions are required. The script imports `ep2`, `ep3`, `ep4` and `fraccover8` unchanged. No Lean files changed.
