# EP4 — an explicit induced odd embedding of $M(k,k)$ for every odd $k$ (Erdős #530, BOUND P9d, t-6aa6d6c2b4)

Follow-up to [EP2.md](EP2.md) §5 item 1 and [EP3.md](EP3.md) §3 "Lifting to the host". [Script](ep4.py) · [Log](ep4.log)

**Result.** For every odd $k\ge3$ there is an explicit placement, given by formulas in $k$ with no search, of an odd subdivision of the Möbius grid $M(k,k)$ as an **induced** subgraph $G[X]$ of the two-pair host with sums $\{0,\delta\}$ and lengths $\{1,D\}$. Here $\delta=5$, $D=B=13k$, $F_0=39k$, $n=|X|=(55k^2-18k-3)/2$, every routed path has odd length $\ge5$, and $\Delta(G[X])=4$ [paper proof, §2]. `ep4.py` builds it for every odd $k\le25$ and asserts the exact induced edge set [exact computation, §3]. This closes EP2 §5 item 1, so EP3 §4's all-odd-$k$ claim is now conditional only on P9c (§4).

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

## 1. The placement

**Parameters.** $s=5$ (grid edge length, odd), $g=2$, $h=6$, $\delta=5$, and
$$X_0=hk+3,\quad Y_0=gk+1,\quad X_r=X_0+s(k-1),\quad D=X_r+gk+2=13k,\quad F_0=3D.$$
A **cell** $(y,c)$ (row $y$, column $c$) has the site $\sigma(y,c)=F_0+c+Dy>0$. Every cell used below has $1\le c\le D-2$ and $1\le y\le Y_0+s(k-1)$.

**Grid.** Put $R_i=Y_0+si$ and $C_j=X_0+sj$. The branch vertex $(i,j)$ of $M(k,k)$ is $\sigma(R_i,C_j)$. Each grid edge is the straight segment of $s+1$ cells between its two ends.

**Closure path $r$** ($0\le r<k$), from $(r,k-1)$ to $(k-1-r,0)$. Put $E_r=X_r+g(r+1)$, $T_r=Y_0-g(r+1)$, $W_r=X_0-h(k-r)$ and $R'_r=R_{k-1-r}$. The path has five pieces:
- $a_r$: east along row $R_r$, columns $X_r..E_r$;
- $v_r$: north along column $E_r$, rows $R_r..T_r$;
- $t_r$: west along row $T_r$, columns $E_r..W_r$, with the bridges below;
- $\ell_r$: south along column $W_r$, rows $T_r..R'_r$;
- $n_r$: east along row $R'_r$, columns $W_r..X_0$.

**Bridges.** A bridge at column $b$ on row $T$ replaces the five steps from $(T,b+3)$ to $(T,b-2)$ by the two steps $\sigma(T,b+3)\to-\sigma(T,b-2)\to\sigma(T,b-2)$. This is legal because $\sigma(T,b+3)+(-\sigma(T,b-2))=\delta$ and $\sigma(T,b-2)+(-\sigma(T,b-2))=0$. The cells of columns $b-1..b+2$ on that row are not used.

$t_r$ has a bridge at $b=W_q$ for each $q>r$ (crossings), and for **even** $r$ one extra bridge at $b=m:=X_0+s(k-1)/2$, above the grid.

**Lengths.** Before bridges, path $r$ has Manhattan length $M_r=4g(r+1)+2s(k-1)+2h(k-r)$, which is even. Each bridge shortens it by 3, so $\ell_r=M_r-3b_r$ with $b_r=(k-1-r)+[r\text{ even}]$. Since $k-1$ is even, $b_r\equiv r+[r\text{ even}]\equiv1\pmod2$. So **every $\ell_r$ is odd**, and $\ell_r\ge M_r-3k>5$. Grid paths have length $s=5$.

Summing gives $n=k^2+2k(k-1)(s-1)+\sum_r(\ell_r-1)=(55k^2-18k-3)/2$ [paper proof; the script asserts both forms].

## 2. $G[X]$ has exactly the routed edges [paper proof]

**Lemma A (host adjacency on these sites).**
1. Two positive sites $\sigma(y,c),\sigma(y',c')$ are adjacent iff the cells are at $L^1$-distance 1. Their sum is $\ge2F_0>\delta$. Their difference is $(c-c')+D(y-y')$ with $|c-c'|\le D-3$, which equals $\pm1$ or $\pm D$ only when $|c-c'|+|y-y'|=1$.
2. A negative site $-x$ is adjacent to a positive site $y$ iff $y\in\{x,x+\delta\}$. Here $|y-(-x)|=x+y>D$, and $y-x\in\{0,\delta\}$ is the sum rule.
3. Two negative sites $-x,-x'$ are adjacent iff $|x-x'|\in\{1,D\}$, since their sum is negative.

So it suffices to show the following for the positive cells, the bridge sites, and each case of Lemma A.

**(P) Positive–positive.** Two positive cells of $X$ at $L^1$-distance 1 are consecutive on one routed path. Equivalently, every two distinct pieces are at distance $\ge2$, except where consecutive pieces of one path share a corner or branch cell. At a shared cell, the two neighbours on different pieces are diagonal (distance 2).

| pieces | why distance $\ge2$ |
|---|---|
| grid ‖ grid | parallel segments are $s\ge3$ apart. A row segment and a column segment meet only at a branch cell; other cells have both coordinates different from that cell's, or differ by $\ge s$ |
| grid – $a_r$ | $a_r$ has columns $>X_r$ except its branch cell. Its first cell $(R_r,X_r+1)$ touches only $(R_r,X_r)$, the branch cell. The column-$X_r$ cells $(R_r\pm t,X_r)$, $t\ge1$, are diagonal or further |
| grid – $n_r$ | symmetric, at column $X_0$ |
| grid – $v_r,t_r,\ell_r$ | $E_r\ge X_r+2$, $T_r\le Y_0-2$, $W_r\le X_0-6$ |
| $a_r$ – $a_q$, $n_r$ – $n_q$ ($r\ne q$) | rows differ by $s|r-q|\ge5$ |
| $a_r$ – $v_q$, $r<q$ | $a_r$ has columns $\le E_r=E_q-g(q-r)\le E_q-2$ |
| $v_r$ – $a_q$, $r<q$ | $v_r$ has rows $\le R_r=R_q-s(q-r)$ |
| $v_r$ – $v_q$ | columns differ by $g|r-q|\ge2$ |
| $t_r$ – $t_q$ | rows differ by $g|r-q|\ge2$ |
| $t_r$ – $v_q$, $r<q$ | $v_q$ crosses row $T_r$ at column $E_q\ge E_r+2$, beyond $t_r$'s east end $E_r$ |
| $t_q$ – $v_r$, $r<q$ | $v_r$ has rows $\ge T_r=T_q+g(q-r)\ge T_q+2$ |
| **$t_r$ – $\ell_q$, $r<q$ (crossing)** | $\ell_q$ (column $W_q$) passes row $T_r$. $t_r$ has a bridge at $b=W_q$, so its row-$T_r$ cells avoid columns $W_q-1..W_q+2$. Its nearest cells $(T_r,W_q-2)$ and $(T_r,W_q+3)$ are at distance 2 and 3 from $(T_r,W_q)$, and at distance $\ge3$ from $(T_r\pm1,W_q)$ |
| $t_q$ – $\ell_r$, $r<q$ | $t_q$ has columns $\ge W_q=W_r+h(q-r)\ge W_r+6$ |
| $\ell_r$ – $\ell_q$ | columns differ by $h|r-q|\ge6$ |
| $n_r$ – $\ell_q$, $r<q$ | $\ell_q$ ends at row $R'_q=R'_r-s(q-r)$ |
| $n_q$ – $\ell_r$, $r<q$ | $n_q$ has columns $\ge W_q\ge W_r+6$ |
| $a,v$ (columns $>X_r$) – $\ell,n$ (columns $<X_0$) | columns differ by $>s(k-1)$ |
| $a_q,n_q$ – $t_r$ | rows $\ge Y_0$ vs $T_r\le Y_0-2$ |
| one path, non-consecutive pieces | $a_r$/$t_r$: $R_r-T_r\ge g$. $t_r$/$n_r$: $R'_r-T_r\ge g$. $a_r,v_r$ vs $\ell_r,n_r$: columns, as above |

Consecutive pieces of a path meet at one corner cell, and its two path neighbours are diagonal. Inside $t_r$ all cells lie on row $T_r$ with strictly decreasing columns, and two cells are adjacent only if their columns are consecutive. That never happens across a bridge, since $(b+3)-(b-2)=5$. Bridges on $t_r$ do not overlap: consecutive bridge columns differ by $h=6>5$ (the $W_q$), or by $m-W_{k-1}=s(k-1)/2+h>5$. The first landing satisfies $W_{r+1}-2>W_r$, and $m+3<X_r<E_r$. So each closure path is an induced path, and so is each grid segment.

**(N) Positive–negative.** Each negative site of $X$ is a bridge site $-x$ with $x=\sigma(T_r,b-2)$. By Lemma A.2 its positive neighbours are $x$ and $x+\delta=\sigma(T_r,b+3)$. Both lie on $t_r$ and are its path neighbours (column $b+3\le D-2$, so no row wrap).

**(NN) Negative–negative.** If $|x-x'|\in\{1,D\}$, then by A.1 the two landing cells $(T,b-2)$ and $(T',b'-2)$ are adjacent. Landing cells on one row differ by $\ge6$ columns, and rows $T_r$ differ by $\ge2$. So no two bridge sites are adjacent.

Hence $E(G[X])$ is exactly the union of the routed paths. Their interiors are disjoint and avoid the branch cells: different pieces share at most a corner of one path or a branch cell, by (P). Every path has odd length $\ge5$ (§1). Degrees are 4 at interior branch vertices (the right and left columns get the closure path as their fourth edge) and 2 inside paths, so $\Delta(G[X])=4$. ∎

The host parameters as functions of $k$: $S=\{0,5\}$, lengths $\{1,13k\}$, $B=13k$, sites in $[F_0,\,F_0+D(Y_0+s(k-1)+1))\cup(-\infty,0)$, $n=(55k^2-18k-3)/2$.

## 3. Exact check [exact computation]

For each odd $k=3,\dots,25$, `ep4.py` builds the placement from the §1 formulas and asserts the following.
- **Induced edges.** The edge set recomputed from the sites with the host rule (`ep2.host_nbrs`, every site of $X$) equals the union of the routed path edges. Interiors are disjoint and branch-free. For $k\le9$ it also runs `ep2.check_embedding` itself, the $O(n^2)$ pairwise check.
- **Paths.** All paths have odd length; grid paths have length $s$. $\Delta(G[X])=4$.
- **EP2 checks.** `ep2.signed_colouring` (the parity hypothesis of EP2 §2's $\nu\le1$ proof) and `ep2.grid_subgraph_ok`.
- **Closed forms.** $D=13k$, $n=(55k^2-18k-3)/2$, $\ell_r$, the extra bridge iff $r$ is even, and $k(k-1)/2$ crossing bridges.
- **Negative control** ($k=5,7$). Replacing one crossing bridge of path $r=1$ by the straight row makes both checkers reject.

| $k$ | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $n$ | 219 | 641 | 1283 | 2145 | 3227 | 4529 | 6051 | 7793 | 9755 | 11937 | 14339 | 16961 |
| $D=B$ | 39 | 65 | 91 | 117 | 143 | 169 | 195 | 221 | 247 | 273 | 299 | 325 |

EP2's searched hosts had $B=119..173$ for $k=3..9$. The explicit ones are smaller ($B=13k$), and $B=O(k)$ as EP2 §4 needs.

## 4. Consequences for EP2 §4 and EP3 §4

- **EP2 §5 item 1 is closed** [paper proof]: the host exists for every odd $k$, with $\Delta(G[X])=4$ and $B=13k$. EP2 §2's $\nu\le1$ proof applies to it: it needs only an induced odd subdivision of $M(k,k)$.
- **Lifting EP3 §3** [paper proof]. A column member of $H$ maps to an induced odd subdivision $U$ in $G[X]$, since $G[X]$ has no chords. Every path has length $\ge5$, so $U$ is the C4 type with long matching paths, and $x\in H(G[U])$ by EP3 §1. EP3 §3's counting lifts verbatim:
  - every site of $X$ lies on at most one row-pair loop: a closure path or row-$i$ edge lies only on the loop of rows $\{i,k-1-i\}$, and a column edge lies on none;
  - every site lies in at most one column (vertical grid edges and branch cells of column $j$; other sites in none).
  So $|Z|\le(k-3)/2$ misses some loop and two columns, and $\tau_{\rm col}\ge(k-1)/2$ in the host.
- **So EP3 §4's all-odd-$k$ claim** ($\nu_{\rm nhp}=1$, $\tau_{\rm nhp}\ge(k-1)/2$ at $\Delta=4$, $B=13k$) **is now conditional only on P9c** (t-4043da80f3): the paper step $w\cdot x>\alpha_w$ for long C4-type odd-$K_4$s, which makes each column member non-h-perfect. EP3 already checks it exactly for $k\le9$.
- **[paper proof]** Each of these cores occurs as a component of a final-refinement terminal graph. The all-width construction and its $O(k^{4/3})$ level cutoff are in [EP4TERM](EP4TERM.md).

## Reproduce

```
cd experiments/erdos530/upper-terminal-hperfect
python3 -B ep4.py > ep4.log          # optional args: a list of odd k
```
- **Cost:** one run took 1 min 59 s wall with peak RSS 76 MB (`/usr/bin/time -v`); $k=25$ alone takes 42 s.
- **Reproducibility:** a second run reproduced `ep4.log` byte for byte (`cmp`).
- **Dependencies:** stdlib only. It imports `ep2.py` (and through it `ep.py`) unchanged; `ep2.py`'s output is unchanged.
- **Determinism:** the output is deterministic. Timings go to stderr only, and the script refuses to run without assertions.
