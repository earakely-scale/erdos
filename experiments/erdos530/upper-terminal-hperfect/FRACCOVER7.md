# The Möbius cover inequality by row induction: reduction to subdivisions that touch the outer rows

Erdős #530, BOUND P9bv (t-b09837c1b0). Follow-up to [FRACCOVER5](FRACCOVER5.md) §3 and [FRACCOVER6](FRACCOVER6.md) §3 [open]. [Script](fraccover7.py) · [Run log](fraccover7.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Outcome (c): a sharp reduction.** The lemma is generalised from the square grid $M(k,k)$ to rectangular Möbius grids $M(h,k)$ with $h\le k$ rows. The new statement is proved on paper for every subdivision that avoids the outer mirror row pair, by induction on $h$ with $k$ held fixed, and for all of $h=3$. What remains is exactly the class of subdivisions that meet the outer row pair of some $M(h,k)$ with $5\le h\le k$. That class is tested, together with the rest, for every odd $3\le h\le k\le13$.

Inducting on the number of rows instead of on $k$ avoids the obstacle the task warns about. With $k$ fixed, the weights of $M(h,k)$ restricted to its inner rows are *exactly* $k$ times the weights of $M(h-2,k)$. A plain step from $k-2$ to $k$ fails because the ratio $k/(k-2)$ would have to change to $(k-2)/(k-4)$; here the ratio never changes.

## 0. Setting

Let $k\ge3$ and $h\ge3$ be odd, and let $n=(h-1)/2$. The graph $M(h,k)$ (`ep2.mobius(h,k)`) has the following parts:

- sites $(r,c)$ with $0\le r<h$ and $0\le c<k$;
- grid edges;
- closure edges $(r,k-1)(h-1-r,0)$.

The layer of a site is $d(r,c)=\min(r,h-1-r)$. The weights and the target are
$$
w^{(h)}_d=(k-2)^{n-1-d}k^d\ (d<n),\qquad w^{(h)}_n=w^{(h)}_{n-1},\qquad D(h,k)=(2k+2)k^{n-1}.
$$

**$L(h,k)$:** every odd-$K_4$ subdivision $K$ of $M(h,k)$, meaning a $K_4$ subdivision whose four faces are odd cycles, satisfies $w^{(h)}(K)\ge D(h,k)$.

For $h=k$ these are FRACCOVER3's weights and $D$, so $L(k,k)$ is FRACCOVER5 §3's missing lemma. The column members of FRACCOVER5 §1 exist in $M(h,k)$ for every $h$, and they attain $D(h,k)$. The identity $2k\,w_a+2S_a=D$ used there depends only on the ratio $k/(k-2)$, not on $h$. So $D(h,k)$ is the right target.

**$T(h,k)$ (the remaining case):** the inequality of $L(h,k)$ for those $K$ that contain a site of row $0$ or of row $h-1$.

## 1. Lemma A: the inner rows [paper proof]

*For odd $h\ge5$ and odd $k\ge3$: if $L(h-2,k)$ holds, then $w^{(h)}(K)\ge D(h,k)$ for every odd-$K_4$ subdivision $K$ of $M(h,k)$ that avoids rows $0$ and $h-1$.*

*Proof.* The map $(r,c)\mapsto(r+1,c)$ sends $M(h-2,k)$ isomorphically onto the subgraph of $M(h,k)$ induced by rows $1,\dots,h-2$:

- grid edges go to grid edges;
- the closure $(r,k-1)(h-3-r,0)$ goes to $(r+1,k-1)(h-1-(r+1),0)$, a closure of $M(h,k)$;
- a closure of $M(h,k)$ with both ends in rows $1,\dots,h-2$ comes from one of $M(h-2,k)$.

Cycle lengths are preserved, so $K$ is an odd-$K_4$ subdivision of $M(h-2,k)$. Under the map the layer drops by one, and
$$
w^{(h)}_{d+1}=(k-2)^{n-2-d}k^{d+1}=k\cdot w^{(h-2)}_d\quad(d+1<n),\qquad w^{(h)}_n=w^{(h)}_{n-1}=k\,w^{(h-2)}_{n-2}=k\,w^{(h-2)}_{n-1},
$$
with $D(h,k)=(2k+2)k^{n-1}=k\cdot D(h-2,k)$. Hence $w^{(h)}(K)=k\cdot w^{(h-2)}(K)\ge k\,D(h-2,k)=D(h,k)$. $\square$

**[exact computation]** `lemma_a_bookkeeping` asserts the induced-subgraph isomorphism and both weight identities for every odd $5\le h\le k\le25$.

## 2. Lemma B: three rows [paper proof]

*For every odd $k\ge3$, $L(3,k)$ holds. Here every weight is $1$ and $D(3,k)=2k+2$, so the statement is that every odd-$K_4$ subdivision of $M(3,k)$ has at least $2k+2$ vertices.* The bound is tight: the column member at level $0$ consists of the outer $2k$-cycle and two middle sites.

**Notation.** Gap $g\in\{0,\dots,k-1\}$ is the set of edges between columns $g$ and $g+1$; gap $k-1$ is the set of closures. Grid edges inside a row and closures are *horizontal*, and the other edges are *vertical*. The horizontal subgraph is the disjoint union of two cycles:

- $R$, the middle row, a $k$-cycle closed by $(1,k-1)(1,0)$;
- $O$, a $2k$-cycle $(0,0),\dots,(0,k-1),(2,0),\dots,(2,k-1),(0,0)$, formed by rows $0$ and $2$ with two closures.

Each gap contains one edge of $R$ and two edges of $O$, at antipodal positions $j$ and $j+k$ of $O$. Every vertical edge has one end in $R$ and one in $O$.

**(B1) Every odd cycle $C$ crosses every gap an odd number of times.** Colour $(r,c)$ by $r+c\bmod2$. Grid edges join different colours. A closure $(r,k-1)(h-1-r,0)$ joins equal colours, because $(r+k-1)-(h-1-r)=2r+k-h$ is even. So $|C|\equiv(\text{number of closures in }C)\pmod 2$.

The strip shift $s(r,c)=(r,c+1)$, $s(r,k-1)=(h-1-r,0)$, is an automorphism. It maps gap $g$ onto gap $g+1\bmod k$ and vertical edges onto vertical edges. So the number of times $C$ crosses gap $g$ equals the number of closures in $s^{k-1-g}C$, which is $\equiv|C|\equiv1$. (This holds in every $M(h,k)$ with $h,k$ odd.)

**Proof of Lemma B.** Let $K$ be an odd-$K_4$ subdivision with $|K|\le 2k+1$. Let $x_g$ be the number of edges of $K$ in gap $g$, $X=\sum_g x_g$ the number of horizontal edges of $K$, and $V$ the number of vertical edges of $K$. A $K_4$ subdivision has $|E(K)|=|K|+2$, so $X+V\le 2k+3$.

*$X\ge 2k$.* Every edge of $K$ lies on exactly two faces. So $2x_g$ is the sum over the four faces of their crossings of gap $g$, and each crossing count is odd by (B1). Hence $2x_g\ge4$, and $x_g\ge2$ for every $g$.

*$V\ge2$.* A branch vertex has degree $3$ in $K$, but every site has only two horizontal edges. So each of the four branch vertices is an end of a vertical edge of $K$.

Together these leave only $V=2$ (with $X\le 2k+1$) and $V=3$ (with $X=2k$).

*$V=2$.* The two vertical edges have the four branch vertices as their ends, so each of them is a whole branch path. These two branch paths are disjoint, hence opposite: $pq$ and $p'q'$ with $p,p'\in R$ and $q,q'\in O$. The other four branch paths contain no vertical edge, so each lies inside $R$ or inside $O$. But the branch path $pq'$ joins $R$ to $O$, a contradiction.

*$V=3$ and $X=2k$.* Now $x_g=2$ for every $g$, so four odd crossing counts sum to $4$. Every face therefore crosses every gap exactly once, and so it has exactly $k$ horizontal edges and some number $v_F$ of vertical edges. Since $|F|=k+v_F$ is odd, $v_F$ is even, and $\sum_F v_F=2V=6$.

A face with $v_F=0$ is a cycle in $R\sqcup O$ of length $k$, so it is $R$. Two faces cannot both be $R$. So the values $v_F$ are $0,2,2,2$, and $R$ is a face, with branch vertices $a_1,a_2,a_3\in R$. The fourth branch vertex $b$ lies in $O$. Each spoke $ba_i$ meets $R$ only at $a_i$, so it is a path in $O$ followed by one vertical edge into $a_i$. This uses all three vertical edges, so the face $R$ contains none of them.

The vertex $b$ has only two $O$-edges. So one spoke is the single vertical edge $ba_1$, and the other two spokes leave $b$ along $O$ in opposite directions, to $o_2$ and $o_3$. The $O$-edges of $K$ are therefore exactly a path $P=o_2\cdots b\cdots o_3$ in $O$. Since $R$ supplies one edge of every gap and $x_g=2$, $P$ has exactly one edge per gap, so $P$ has $k$ edges. Its ends are then antipodal on $O$, $o_2=(0,c)$ and $o_3=(2,c)$ for one column $c$. Their only neighbours in $R$ give $a_2=a_3=(1,c)$, a contradiction. $\square$

**[exact computation]** (B1) is asserted on *every* odd cycle of $M(3,k)$ for odd $k\le9$ (46,767 cycles at $k=9$), and on every light odd cycle of every host in §4. $L(3,k)$ itself is checked for odd $k\le13$ (§4).

## 3. The reduction [paper proof]

**Theorem.** *Let $k$ be odd. If $T(h,k)$ holds for every odd $5\le h\le k$, then $L(h,k)$ holds for every odd $3\le h\le k$. In particular FRACCOVER5 §3's lemma $L(k,k)$ holds, and with FRACCOVER5 §1, $\tau^*_{\rm nhp}=c_k$ on every host of FRACCOVER5 item 1.*

*Proof.* Induction on $h$. The case $h=3$ is Lemma B. For $h\ge5$, a subdivision $K$ either meets row $0$ or row $h-1$, which is the case $T(h,k)$, or it avoids both, which is Lemma A together with $L(h-2,k)$. $\square$

So the whole lemma for all odd $k$ now rests on one statement:

> **[open] $T(h,k)$, odd $5\le h\le k$:** every odd-$K_4$ subdivision of $M(h,k)$ that meets the outer mirror row pair has weight $\ge (2k+2)k^{(h-3)/2}$.

Equality holds in $T(h,k)$ for the column member at level $0$: the outer row-pair loop plus two full columns. The outer layer is the cheapest, since $w_0=w_1\cdot\frac{k-2}{k}$. A proof of $T$ has to pay for the outer vertices and for the crossing into the inner band. Lemma B's gap-crossing count (B1) does this for $h=3$, and it applies to every $M(h,k)$. For $h\ge5$ it gives $x_g\ge2$ but no longer controls the vertical structure.

**Update (P9ch, t-0ac5e1aa2d):** [FRACCOVER10](FRACCOVER10.md) treats all rectangular hosts $M(h,k)$: $\tau_{\rm nhp}=\min(h,k)-1$, the fractional value given $L(h,k)$, and the failure of $L(h,3)$ for $h\ge5$.

## 4. Exact rows [exact computation]

`fraccover7.py` runs FRACCOVER3's relaxed face plus three-arm bound (`fraccover5._cover_chunk`, unchanged) for every odd $3\le h\le k\le13$. It uses one face per orbit of the order-$4k$ group $\langle s,t\rangle$ of $M(h,k)$, where $t(r,c)=(r,k-1-c)$ and $s^k$ is the row flip. The faces are enumerated with fraccover6's helpers (`_pruning`, `prefixes`, `_reps_compute`, `normalise`, unchanged). FRACCOVER6 §1's orbit argument applies verbatim, because $s^{-c}$ moves a site of layer $d$ to $(d,0)$ or $(h-1-d,0)$, and $s^k$ swaps those two.

Cross-checks:

- For $k\le9$, the union of the orbits is asserted equal to `fraccover3.light_odd_cycles_pruned`, and the statistics are asserted equal to `fraccover3.verify_cover` run without symmetry.
- For $h=k$, (cutoff, light odd cycles, pairs) are asserted equal to FRACCOVER3–6's logged rows.
- In every row the least bound is asserted to be exactly $D(h,k)$.

This checks the full $L(h,k)$, and therefore $T(h,k)$, the remaining case.

| $k$ | $h$ | $D(h,k)$ | light odd cycles | orbits | pairs |
|---:|---:|---:|---:|---:|---:|
| 11 | 3, 5, 7, 9 | 24, 264, 2,904, 31,944 | 1, 23, 155, 507 | 1, 2, 6, 15 | 22, 924, 9,350, 40,920 |
| 11 | 11 | 351,384 | 1,739 | 45 | 175,274 |
| 13 | 3, 5, 7, 9, 11 | 28, 364, 4,732, 61,516, 799,708 | 1, 27, 183, 599, 1,899 | 1, 2, 6, 15, 42 | 26, 1,300, 13,234, 57,928, 229,502 |
| 13 | 13 | 10,396,204 | 5,253 | 110 | 761,852 |

The log has every row for $k=3,\dots,13$. In all of them the minimum is exactly $D(h,k)$, so the rectangular generalisation is tight.

**[open]** $T(h,k)$ on paper for $h\ge5$. Exactly, $k\ge15$ with $h<k$ is not run here, and $h=k=15$ is FRACCOVER6's row.

## Reproduce

```sh
cd experiments/erdos530/upper-terminal-hperfect
python3 -IB fraccover7.py | cmp - fraccover7.log
```

Measured: 68 s wall on 4 workers ($h=k=13$ takes 49 s), peak RSS 64,132 KiB (GNU time). Timings go to stderr. `--workers N` sets the pool size, and the log does not depend on it. No LP or MILP solver is used, and assertions are required. The script imports `ep2`, `fraccover3`, `fraccover5` and `fraccover6` unchanged. No Lean files changed.
