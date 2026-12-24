# The packing side of the Möbius closed form for every odd k, and the k = 13 row

Erdős #530, BOUND P9z (t-5939cb5201). Follow-up to [FRACCOVER4](FRACCOVER4.md) §3, its [open] on odd $k\ge13$, with the definitions of [FRACCOVER2](FRACCOVER2.md) and [FRACCOVER3](FRACCOVER3.md). [Script](fraccover5.py) · [Run log](fraccover5.log)

Labels: **[paper proof]**, **[exact computation]**, **[open]**.

**Answer (b): the packing side in general, plus the $k=13$ row exactly.** Write $m=\lfloor k/2\rfloor$ and

$$
c_k=\frac k2-\frac{k^2}{2(k+1)}\Big(\frac{k-2}{k}\Big)^{m}.
$$

1. **[paper proof]** For every odd $k\ge3$ and every induced odd subdivision $G$ of $H=M(k,k)$ in which every routed edge has odd length $\ge3$, $\tau^*_{\rm nhp}(G)\ge c_k$. This covers EP2's hosts ($k\le11$) and [EP4](EP4.md)'s explicit host, which exists for every odd $k$. The packing is FRACCOVER2 §2's column families plus central translates, with closed-form masses (§1).
2. **[exact computation]** At $k=13$ the matching cover holds: every odd-$K_4$ subdivision of $M(13,13)$ has weight $\ge D$ under FRACCOVER3's closed-form weights. This step does not depend on the host. On EP4's host at $k=13$ (4,529 sites), the packing is also certified witness by witness. So

$$
\tau^*_{\rm nhp}(G_{13})=c_{13}=\frac{3426541}{799708}\approx4.2847 .
$$

3. **[open]** The cover side for odd $k\ge15$. §3 states the single missing lemma.

**Host change at $k=13$ [exact computation].** EP2's router has no $k=13$ host: `ep2.embed_mobius(13,13,9,5,5,30,5)` stops with `routing failed` after all 30 tries (2 min 09 s, 98 MB). So "EP2's square Möbius host" is defined only for $k\le11$, and the $k=13$ row uses EP4's explicit host ($\delta=5$, $D=B=13k$). §2 explains why the cover side transfers unchanged between hosts. `fraccover5.py` recomputes rows $k=3,\ldots,11$ on EP4's hosts as well. They agree with FRACCOVER2–4's values, which were computed on EP2's hosts.

| $k$ | Weights $w_0,\ldots,w_m$ | $D$ | Cutoff $L$ | Light odd cycles | Cycle/centre pairs | EP4 sites | Witnesses | $c_k$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1, 1 | 8 | 4 | 1 | 6 | 219 | 9 | 9/8 |
| 5 | 3, 5, 5 | 60 | 34 | 11 | 180 | 641 | 30 | 7/4 |
| 7 | 25, 35, 49, 49 | 784 | 440 | 99 | 3,598 | 1,283 | 77 | 267/112 |
| 9 | 343, …, 729, 729 | 14,580 | 8,018 | 415 | 26,856 | 2,145 | 162 | 4889/1620 |
| 11 | 6561, …, 14641, 14641 | 351,384 | 190,332 | 1,739 | 175,274 | 3,227 | 297 | 38881/10648 |
| 13 | 161051, …, 371293, 371293 | 10,396,204 | 5,569,394 | 5,253 | 761,852 | 4,529 | 494 | 3426541/799708 |

## 1. The packing for every odd k [paper proof]

Fix odd $k\ge3$ and $G$ as in item 1. Let $w_d=(k-2)^{m-1-d}k^d$ for $d<m$, $w_m=w_{m-1}$, and $D=(2k+2)k^{m-1}$ (FRACCOVER3 §1). Layer $d$ means rows $d$ and $k-1-d$, so $2k$ grid vertices for $d<m$ and $k$ for the middle row $d=m$.

**Witnesses are non-h-perfect.** A column member (EP3 §3) is the row-pair loop $A_a$ plus two column segments. EP3 §3 proves on paper that it is a $K_4$ subdivision of $H$ with all faces odd. A central translate is the face $U_0M_0B_0\cdots B_{k-1}U_0$, which has length $k+2$ and is odd; $B_{k-1}U_0$ is the closure edge from row $m+1$ to row $k-1-(m+1)=m-1$. Its centre $M_1$ has three arms: $(M_1,U_1,U_0)$ of length 2, $(M_1,\ldots,M_{k-1},M_0)$ of length $k-1$, and $(M_1,B_1)$ of length 1. They meet the face at positions $0,1,3$, so their signatures are $2+0,\ k-1+1,\ 1+3\equiv0,1,0\pmod 2$. These alternate, so all four faces are odd (FRACCOVER2 §1). The translates are images under the strip shift, an automorphism of $H$.

Lift each witness to $G$ by replacing every $H$-edge with its whole route. Every route has odd length, so face parities are kept. $G$ is induced, and a route's interior meets no other route and no branch vertex. So the induced subgraph of $G$ on a lifted witness is exactly the lifted odd-$K_4$ subdivision. It is triangle-free, because every side has length $\ge3$. No side has length 1, so EP3C's C4 exception (both matching paths of length 1) cannot occur. **[EP3C](EP3C.md) (paper proof)** then gives that it is not h-perfect.

**Each witness has cover weight exactly $D$.** Column member $a<m$ has layer profile $2k$ at layer $a$, $4$ at each layer $a<d<m$, and $2$ at layer $m$. Its weight is

$$
2k\,w_a+4\sum_{d=a+1}^{m-1}(k-2)^{m-1-d}k^d+2w_m
=2(k-2)^{m-1-a}k^{a+1}+2\big(k^m-(k-2)^{m-1-a}k^{a+1}\big)+2k^{m-1}=D .
$$

This uses $\sum_{d=a+1}^{m-1}x^{m-1-d}y^d=(y^m-x^{m-1-a}y^{a+1})/(y-x)$ with $y-x=2$. A central translate has $k+2$ vertices in layer $m-1$ and $k$ in layer $m$, so its weight is $(2k+2)k^{m-1}=D$.

**Masses.** Put $\mu_a=((k-2)/k)^a$ for $a<m-1$, $s=\sum_{a<m-1}\mu_a=\frac k2\big(1-(\frac{k-2}k)^{m-1}\big)$, and $r=k-2s=k(\frac{k-2}k)^{m-1}>0$. Put $\mu_{m-1}=r/(2(k+1))$ on the last column family and $c=r/(k+1)$ on the $2k$ central translates. Each family's mass is split equally among its members. All masses are positive.

**Loads.** Every column family uses all column pairs, and the central translates form a full shift orbit. So the load is constant on each layer and equals (weighted layer count)/(layer size), as in FRACCOVER2 §2. That gives:

- Layer $a<m-1$: $\mu_a+\frac2k\sum_{b<a}\mu_b=1$, from $\mu_a=1-\frac2k\sum_{b<a}\mu_b$, which is the recursion for $((k-2)/k)^a$.
- Layer $m-1$: $\frac{1}{2k}\big(4s+2k\mu_{m-1}+(k+2)c\big)=1$.
- Layer $m$: $\frac1k\big(2s+2\mu_{m-1}+kc\big)=1$.

Substituting $\mu_{m-1},c$ reduces the last two to $4s+r\frac{k+k+2}{k+1}=4s+2r=2k$ and $2s+r\frac{1+k}{k+1}=2s+r=k$. Both hold by the definition of $r$.

A route interior lies only in witnesses that use that $H$-edge, so its load is at most the load of either endpoint, which is 1.

**Total.** $s+\mu_{m-1}+c=s+\frac{3r}{2(k+1)}=\frac k2-\frac r2\cdot\frac{k-2}{k+1}=c_k$. Weak LP duality gives $\tau^*_{\rm nhp}(G)\ge c_k$, and the cover total $\sum_v w_v/D$ equals $c_k$ (FRACCOVER3's `algebra_check`). At $k=11$ the masses are $1, 9/11, 81/121, 729/1331, 2187/10648$ and $2187/5324$ (FRACCOVER4 §1), matching the formulas.

**[exact computation]** `fraccover5.py` re-certifies every witness with `ep3.check_atom_full` and sums the loads exactly. It does this unchanged (`fraccover2.verify_packing`) on EP4's hosts for $k=3,\ldots,13$, as a check on the paper proof.

## 2. The cover at k = 13 [exact computation, host-independent]

FRACCOVER2 §1's reduction uses three facts about the host: $G$ is an induced subdivision of $H$, the routes are odd, and $G$ is triangle-free. Under these, a fractional cover on grid vertices with weights $w/D$ is valid iff every odd-$K_4$ subdivision $K$ of $H$ has $w(K)\ge D$. This condition is about $H$ alone. EP4 §2 proves all three facts for its host [paper proof], and `fraccover5.py` re-asserts them: embedding, odd route lengths $\ge5$, and no triangle.

`fraccover5.py` runs FRACCOVER3's check on $H=M(k,k)$ with no host built. It uses the pruned list of light odd cycles (`fraccover3.light_odd_cycles_pruned`, unchanged) and, for every cycle, centre, contact triple and parity, the same integer three-arm bound as `fraccover3.verify_cover`. The only change is that the cycles are dealt to worker processes. For $k\le9$ the script asserts that the parallel statistics equal the sequential `fraccover3.verify_cover` output. At $k=11$ they reproduce FRACCOVER4's logged numbers (cutoff 190,332, 1,739 cycles, 175,274 pairs, least bound $D$).

At $k=13$: 5,253 light odd cycles of cost at most 5,569,394 and 761,852 cycle/centre pairs. The least relaxed face plus three-arm cost is exactly $D=$ 10,396,204. So the cover has total $c_{13}$, which with §1 gives the displayed equality.

## 3. What is still open: the cover inequality for k ≥ 15

**[open] Missing lemma.** For odd $k\ge15$, every odd-$K_4$ subdivision $K$ of $M(k,k)$ satisfies

$$
\sum_{v\in K}w_{d(v)}\ \ge\ (2k+2)k^{m-1},\qquad w_d=(k-2)^{m-1-d}k^d\ (d<m),\ w_m=w_{m-1},
$$

where $d(v)$ is the layer of $v$. With §1 this gives $\tau^*_{\rm nhp}=c_k$ on every host of item 1. Equality holds for every column member and central translate (§1). The exact runs show the minimum is exactly $D$ for $k\le13$.

The method does not scale. Here is what was tried and what it cost:

| $k$ | Light odd cycles | Cycle/centre pairs | Cover time |
|---:|---:|---:|---|
| 9 | 415 | 26,856 | 27 s sequential (FRACCOVER3) |
| 11 | 1,739 | 175,274 | 240 s sequential (FRACCOVER4) |
| 13 | 5,253 | 761,852 | 825 s with 4 workers (this run) |

The cycle count grows by about $4\times$ per step and the pair count by about $6$–$7\times$. A paper proof would most likely follow FRACCOVER2 §1's structure:

- a light odd face must use an odd number of closure edges, because the $k\times k$ grid is bipartite and a closure edge $(r,k-1)(k-1-r,0)$ joins two vertices of the same colour, since $(r+k-1)+(k-1-r)$ is even;
- the three parity arms then have to cross from the face's layers towards the boundary.

The weights $w_d$ grow geometrically by the factor $k/(k-2)$ towards the middle, which is exactly the ratio that makes the column profiles tight. This was not attempted on paper in this task.

**Update (P9ab, t-2346465d87):** [FRACCOVER6](FRACCOVER6.md) reduces the check by the order-$4k$ symmetry group of $H$. It reruns $k\le13$ in about 1 min and adds $k=15$ as an exact row: the minimum is $D$. Odd $k\ge17$ stays [open].

## Reproduce

From this folder, with EP3's existing Python dependencies (scipy):

```sh
python3 -IB fraccover5.py > /tmp/fraccover5.log
cmp /tmp/fraccover5.log fraccover5.log
```

The recorded run (k = 3..13) took 24 min 25 s wall on 4 workers (k = 13: 825 s cover, 375 s packing), with peak RSS 86,620 KiB per process (GNU time, largest process). Timings go to stderr. The log does not depend on the worker count; `--workers N` sets it (default `os.cpu_count()`). `python3 -IB fraccover5.py K ...` runs only the given odd rows.
