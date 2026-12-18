# DENSITY2 for every tie order (Erdős #530)

[DENSITY2](DENSITY2.md) gives $t=\Theta(m^{19/24}(\log m)^{-1/3})$ isolated five-wheels for the census's lexicographic order of ties. Lean leaves the choice of a candidate within a rule unspecified. [Lean candidate selection](../../../../ErdosSwarm/Erdos530Gap/Queries.lean)

- **[exact computation]** The DENSITY2 host is **not** order-independent. At $L=6$ in both tables, the reverse-lexicographic order and all ten seeded random orders end in a different graph. Each of them answers Yes to at most one mark, and only a few wheels end certified. The orders are listed below.
- **[paper proof]** A repaired layout keeps the exponent and gives the same final graph for every tie order: $kw$ isolated five-wheels and $10kh'$ isolated helper edges, with $w=T-2K+1$ and $h'=2K-1$. For either table and $L=\lceil m^{1/8}\rceil$, $t=k(T-2K+1)=\Theta(m^{19/24}(\log m)^{-1/3})$.
- **[exact computation]** At five rows (ordinary $L=6,8$ and $L=8$ with two pools; final $L=6,7$), the repaired host gives the same edge set, the same live set and the same $t$ under the lexicographic order, the reverse order and ten seeded random orders.

## [exact computation] Why the DENSITY2 host depends on the order

In DENSITY2 a record pair has load exactly $T=w+h$. A wheel edge pair of the same length has the same $w-1+1+h=T$ rectangles, plus up to $2(K-1)$ progressions. A dummy pair also has load at least $T$. All three kinds are eligible for rule 4 at the start. The lexicographic order happens to query the record pairs first, since their sites are the smallest. Any other order may instead query a wheel edge or dummy pair first. That pair is not in the target, so the answer is No and it becomes an edge. The rectangle it forms with its record pair is then no longer edge-free, so that record falls to load $T-1$ and is never queried.

The log replays DENSITY2's unmodified host (`density2.make_host`) at $L=6$ in both tables under the twelve orders below. The lex order reproduces DENSITY2. Every one of the 22 other replays yields a different final graph, with at most one mark recorded and at least nine left live. The rest of each transcript is No answers on wheel or dummy pairs, and at most 5 of the 564 (final) or 3 of the 32 (ordinary) wheels end certified. Each of these orders, with its seed, is a counterexample to order independence for the unmodified layout. The table at the end lists them.

## [paper proof] The repaired layout

Keep $D=(0,1,3,7,15,31)$, the quadratic positions of DENSITY2 and their Lemma 1, with $K=2g-1$. Put $h'=2K-1$ and $w=T-h'$.

- **Wheel block.** For $w$ distinct positions $c$ of the quadratic family, the sites are $\Omega+63c+D_x$, with the five rim labels first and the hub last. Its width is $W=63\max c+31$, where $\min c=0$. There are no records or dummies in this block.
- **Record blocks.** Let $0=b_0<b_1<\dots<b_{h'}$ be a Sidon set with doubles; the script uses $b_j=2qj+(j^2\bmod q)$ with $q$ the least prime above $h'$. The edge $\varepsilon=\{x,y\}$ with $x<y$ has length $d_\varepsilon=D_y-D_x\in[1,31]$, and the ten lengths are distinct. Its block holds the **mark** $(u_\varepsilon,v_\varepsilon)$ with $v_\varepsilon=u_\varepsilon+d_\varepsilon$ and the $h'$ **helper pairs** $(u_\varepsilon-64b_j,\ v_\varepsilon+64b_j)$ for $1\le j\le h'$. All helper pairs have the mark's sum. Put $u_\varepsilon=R'A_\varepsilon+64b_{h'}$, with block width $b_w=31+128b_{h'}$, $R'=2b_w+1$ and $A=(0,1,6,10,23,26,34,41,53,55)$, a Golomb ruler and hence a Sidon set with doubles. The **region** of record blocks lies in $[0,\rho]$ with $\rho=55R'+b_w$.
- **Offset.** $\Omega=\max(W,\rho)+\rho+1$, so $\Omega>W+\rho$ and $\Omega>2\rho$. The pool width is $W_0=\Omega+W\le2W+2\rho+1$.
- **Pools.** As in DENSITY2: for $k\ge2$, scale pool $j$ by the $j$-th prime above $W_0$ and place it at $1+RA'_j$ with Erdős–Turán indices $A'_j$ and $R=2s_{k-1}W_0+1$. A four-set across pools needs $s_j\ell=s_{j'}\ell'$ with $0<\ell,\ell'\le W_0<s_j,s_{j'}$, which is impossible. So each pool is an independent copy, and it is enough to treat one pool.

The target $I$ consists of the 20 mark sites per pool. Within a pool, a sum of two mark sites is $R'(A_i+A_j)+128b_{h'}+\{0,d_j,d_i,d_i+d_j\}$, and the last term is at most $62<R'$. $A$ is Sidon with doubles, so the sum determines $\{i,j\}$ and then the pair. Across pools, DENSITY's block-index argument applies. So $I$ is Sidon. The wheel block no longer contains records, so DENSITY2's condition $Y>162$ is not needed.

**Lemma 2 (separation).** Let $a+b=c+e$ be an additive four-set of one pool. Then $\{a,b\}$ and $\{c,e\}$ contain the same number of wheel sites. A four-set with two region sites on each side has block indices with $A_{i_a}+A_{i_b}=A_{i_c}+A_{i_e}$. Hence it lies in one record block, or it has two sites in each of two blocks.

*Proof.* If the two sides contain $i\ne j$ wheel sites, their difference is $(i-j)\Omega$ plus at most $2W$ from wheel offsets and $2\rho$ from region sites. The cases $(1,0)$ and $(2,0)$ would need $\Omega\le2\rho$, and the case $(2,1)$ would need $\Omega\le W+\rho$. For the second claim, the sum of sites in blocks $i,j$ lies in $R'(A_i+A_j)+[0,2b_w]$ and $R'>2b_w$, so $A_{i_a}+A_{i_b}=A_{i_c}+A_{i_e}$; the Sidon property of $A$ then gives $\{i_a,i_b\}=\{i_c,i_e\}$. $\square$

Sums of two wheel sites are at least $2\Omega$. Mixed sums (one wheel site and one region site) lie in $[\Omega,\Omega+W+\rho]$, and region sums are at most $2\rho<\Omega$. So these three ranges are disjoint. A mixed difference is at least $\Omega-\rho>W$, which exceeds every wheel or region difference.

**Lemma 3 (difference census).** Let $\delta>0$.

1. Two region sites at distance $\delta\le31$ form a mark, and then $\delta=d_\varepsilon$ for its edge. Every other region pair has distance at least $32$.
2. Two wheel sites at distance $\delta\le31$ share a position, with labels $x,y$ such that $D_y-D_x=\delta$. If $\delta\ge32$, there are at most $6K$ wheel pairs at distance $\delta$.
3. There are at most $2K$ wheel pairs with any given sum, at most $40K$ region pairs with any given difference, at most $20K$ region pairs with any given sum, and at most $40K$ mixed pairs with any given sum or difference.

*Proof.* (1) Sites in different blocks are more than $R'-b_w>31$ apart. Inside a block, a left–left or right–right distance is $64|b_j-b_l|$, which is either $0$ or at least $64$. A right–left distance is $d_\varepsilon+64(b_j+b_l)$, and this equals $d_\varepsilon$ only for $j=l=0$. (2) The distance is $63(c'-c)+(D_{y}-D_{x})$ with $|D_y-D_x|\le31$. When $c'=c$, the labels are determined because $D$ has distinct differences. When $c'\ne c$, the residue mod 63 fixes $D_y-D_x$ in $[-31,31]$. This determines $(x,y)$, or gives six choices when $x=y$. Then $c'-c$ is fixed and Lemma 1(2) of DENSITY2 allows at most $K$ ordered position pairs. (3) For wheel sums, the residue mod 63 fixes $D_x+D_y\in[0,62]$ and hence $\{x,y\}$, and Lemma 1(1) allows at most $2K$ ordered position pairs. The region has $10\cdot2(h'+1)=40K$ sites. In each remaining case, one site determines its partner. $\square$

**Lemma 4 (initial pair loads).**

1. A mark has load exactly $T$. Its four-sets are the $w$ rectangles $\{u_\varepsilon,v_\varepsilon,(\pi,x),(\pi,y)\}$, one per wheel position $\pi$, and the $h'$ helper four-sets $\{u_\varepsilon,v_\varepsilon,u_\varepsilon-64b_j,v_\varepsilon+64b_j\}$.
2. A wheel pair at one position has load at most $w+2(K-1)=T-1$ if it is a wheel edge, and at most $w-1+2(K-1)=T-2$ otherwise.
3. Every other pair has load at most $86K-2$.

*Proof.* A four-set through a pair $\{a,b\}$ consists of a second pair $\{a',b'\}$ with either the same sum or the same difference, and not both. (1) By Lemma 2, a pair with the mark's sum consists of two sites in block $\varepsilon$. A left–left sum is below $2u$ and a right–right sum is above $2v$. A left–right sum is $u+v+64(b_l-b_j)$, which equals $u+v$ only for $l=j$. So these are the $h'$ helper pairs. A pair at distance $d_\varepsilon$ is not mixed (Lemma 2), and is not another region pair (Lemma 3(1)). A wheel pair at that distance has labels $x,y$ at one position, and there are $w$ of them. (2) Let the pair be $(\pi,x),(\pi,y)$ with $x<y$. A partner with the same sum is a wheel pair whose sum is $2(\Omega+63\pi)+D_x+D_y$. It therefore carries labels $\{x,y\}$ at positions $e\ne f$ with $c_e+c_f=2\pi$. Lemma 1(3) gives at most $K-1$ position pairs, each with two label assignments. A partner with the same difference $D_y-D_x\le31$ is a wheel pair with labels $x,y$ at another position, which gives $w-1$ partners. It may also be the mark of length $D_y-D_x$, which exists exactly when $\{x,y\}$ is a wheel edge (Lemma 3(1)). (3) The load is at most $N^+ + N^- - 2$, where $N^\pm$ count the pairs with the same sum or difference. Because the sum ranges are disjoint, $N^+\le40K$. A non-mark pair at distance $\delta\le31$ is a same-position wheel pair, which is case (2). Otherwise $\delta\ge32$ and $N^-\le6K+40K$ by Lemma 3. $\square$

So if $86K-2<T$, the marks are the only pairs that start at or above $T$.

**Theorem (every tie order).** Let $L\ge6$. Suppose every non-mark pair starts below $T$, and every live vertex of the final graph below has load below $V$. Then for every choice of candidates within rules, the refinement answers Yes to each of the $10k$ marks once, in some order, and to nothing else. It ends with $kw$ isolated five-wheels and $10kh'$ isolated helper edges, and every wheel edge and helper edge carries its mark as its (T5) witness.

*Proof.* We use induction on the number of Yes answers, with this invariant:

- (a) every outstanding mark has exactly the four-sets of Lemma 4(1) alive;
- (b) every other live pair has load below $T$;
- (c) there are no triples and the maximum degree is at most $5<L$;
- (d) the edges are the wheel pairs with the labels of the answered marks' edges, together with those marks' helper pairs.

Under (a)–(c), rules 1–3 are ineligible and the rule-4 candidates are exactly the outstanding marks. So any choice picks an outstanding mark $P$, which lies in $I$. The Yes answer records $P$, which deletes its two sites. By Lemma 4(1), no four-set of another mark contains them. It then inserts the remaining pair of every alive four-set through $P$. By (a), these are the $w$ wheel pairs labelled by $P$'s edge and $P$'s $h'$ helper pairs. Consider a four-set of another outstanding mark $P'$. Apart from pairs that meet $P'$, its only pair is a wheel pair with $P'$'s labels, or a helper pair of $P'$. None of these is inserted, so (a) holds again. Loads never increase, so (b) holds. Rule-4 Yes answers create no triples, a wheel site gains at most five edges and a helper one, so (c) holds, and (d) is immediate.

After the last mark, no pair is eligible. A four-set is alive exactly when it avoids the deleted mark sites and contains no edge. The live set and the edge set are the same for every order, so the alive four-sets are too. Rule 5 is ineligible by hypothesis, so the refinement stops. Every inserted pair has the same difference as its mark (wheel pairs) or the same sum (helper pairs). $\square$

**End vertex loads.** The live four-sets at the end are edge-free. For a wheel site, the four-sets inside the wheel block obey DENSITY2's bound with $n_{\rm pos}=w$:
$$2(w-1)+14(K-1)+11(K-1)(w-1).$$
By Lemma 2, every other four-set through a wheel site $s$ has the form $\{s,s',r,r'\}$ with $s-s'=\pm(r-r')$ and $r,r'$ helpers. An ordered helper pair determines $s'$, so there are fewer than $1600K^2$ such four-sets. For a helper site, the four-sets inside the region number at most $3\binom{40K}{2}$. For the mixed ones, each other helper $r'$ fixes the distance $|r-r'|\ge32$, and Lemma 3(2) leaves at most $12K$ wheel pairs, giving at most $480K^2$, so a helper site has end load below $2880K^2$. A wheel site has end load at most
$$2(w-1)+14(K-1)+11(K-1)(w-1)+1600K^2.$$
Both bounds are below $V$ for large $L$ with $g=\lfloor L/23\rfloor$. Indeed $11(K-1)(w-1)<22gT\le\tfrac{22}{23}LT$, the other terms are $2T+O(L^2)<LT/23$ because $T\ge L^2$, and $V\ge LT$.

## [paper proof] Parameters and exponent

Take $g=\lfloor L/23\rfloor$, so $K=2g-1<L/11$ and $86K-2<8L\le T$ for large $L$. In both tables $T\ge L^2$, and $V\ge LT$ (ordinary $V=L^3=LT$; final $V=1024L^3=64LT$). Lemma 4 and the vertex bound give the hypotheses of the Theorem.

For the width, $q\le2(h'+1)=4K$ by Bertrand, so $b_{h'}<2q(h'+1)\le16K^2$. Hence $b_w=O(K^2)$ and $\rho=O(K^2)=O(L^2)$. The wheel block has $W=\Theta(T^2/g)$ as in DENSITY2, which is at least of order $L^3$. So $W_0\le2W+O(L^2)=O(T^2/g)$, which is DENSITY2's pool width up to a factor of 2. DENSITY2's multi-pool count then applies verbatim. The largest site is $O(k^3\log k\cdot T^2/g)$, and
$$ t=k(T-2K+1)=\Theta\bigl((MgT/\log m)^{1/3}\bigr)=\Theta\bigl(m^{19/24}(\log m)^{-1/3}\bigr) $$
for both tables. Here $|U|=k(6w+40K)$, $|F|=20k$ and $r=10k$. For (T0), $n=O(m^{19/24})$. For (T1), $\Delta=5<L$. For (T2), the edge-free count is at most $\tfrac14|U|$ times the vertex bound, which is $O(kLT^2)=O(m^{7/6})\le24mL^3$.

## [exact computation] Replays

`density2_ties.py` contains a copy of the census refiner whose choice within each rule is pluggable:

- `lex`: the census order, the least candidate;
- `revlex`: the greatest candidate;
- `seed:s`: a uniform choice among the sorted eligible candidates at every step, drawn from `random.Random(s)`.

The index of four-sets is built once per host and shared by the twelve orders (lex, revlex, seeds 1–10). On the lex order, the copy is asserted to agree with the accepted `reach_fastrefine.refine` (live set, edges, record list and origins).

For every row and order of the repaired layout, the script checks:

- every initial pair load from sum and difference counts: marks exactly $T$ and every other pair below $T$, with the class maxima in the table and Lemma 4(2) asserted;
- that the initial rule-4 candidates are exactly the marks, and the transcript is exactly ten Yes answers per pool on the marks;
- the record list, the components (wheels and helper edges) and each edge's origin, which is the mark of its length or the mark of its sum for helper edges;
- the exact $12/5$ against $2$ wheel certificate on every copy;
- the end vertex loads ($<V$) and edge-free count ($\le Q_4$);
- equality of the edge set, live set, $t$, edge-free count and maximum end load with those of the lex run.

The same twelve orders replay the unmodified DENSITY2 host.

**Repaired layout.** "Wheel block" is $W$, "region" is the bound $\rho$ and "max site" is the largest site. The load columns give the exact maxima of the initial loads by class: same-position wheel edge and nonedge pairs, wheel pairs at two positions, pairs inside the record region, and pairs with one wheel and one region site. Every mark has load exactly $T$. Every other maximum is below $T$, and the wheel edge maximum is at most $T-1$ as Lemma 4(2) says. The last column counts the orders whose final edge set, live set, $t$, edge-free count and maximum end load equal those of lex. In every row $t=k(T-2K+1)$.

| $L$ | table | $g$ | pools | $T$ | $K$ | $h'$ | $t$ | wheel block | region | max site | initial four-sets | wheel edge / nonedge load | two-position | region | wheel–region | end vertex load / $V$ | edge-free | orders agreeing |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 6 | ordinary | 2 | 1 | 36 | 3 | 5 | 31 | 58,684 | 1,054,888 | 2,168,462 | 11,834 | 33 / 32 | 21 | 20 | 3 | 144 / 216 | 5,675 | 12/12 |
| 8 | ordinary | 2 | 1 | 64 | 3 | 5 | 59 | 215,680 | 1,054,888 | 2,325,458 | 35,698 | 61 / 60 | 21 | 20 | 2 | 269 / 512 | 16,684 | 12/12 |
| 8 | ordinary | 2 | 2 | 64 | 3 | 5 | 118 | 215,680 | 1,054,888 | 59,486,173,728,317 | 71,396 | 61 / 60 | 21 | 20 | 2 | 269 / 512 | 33,368 | 12/12 |
| 6 | final | 4 | 1 | 576 | 7 | 13 | 563 | 10,110,964 | 6,510,760 | 26,732,690 | 4,718,977 | 569 / 568 | 31 | 31 | 4 | 4,691 / 221,184 | 3,119,167 | 12/12 |
| 7 | final | 4 | 1 | 784 | 7 | 13 | 771 | 18,798,034 | 6,510,760 | 44,106,830 | 8,844,336 | 777 / 776 | 31 | 31 | 5 | 6,514 / 351,232 | 5,854,140 | 12/12 |

At these small $L$ the bound $86K-2<T$ of Lemma 4(3) fails for the ordinary rows, so the claim that only marks reach $T$ rests on the exact loads there. The region is wider than the wheel block in the ordinary rows. This is a constant-factor cost at small $L$; the region is $O(L^2)$ against $W=\Theta(T^2/g)$.

**Unmodified DENSITY2 host** (`density2.make_host`, $h=4(g-1)$ dummies). "Edges" is the size of the final edge set and "certified wheels" counts copies that end as a five-wheel with the exact $12/5$ against $2$ certificate. Queries beyond the rule-4 ones are rule-5 vertex queries.

| $L$ | table | order | record Yes | non-target No | marks left live | edges | certified wheels | same as lex |
|---|---|---|---|---|---|---|---|---|
| 6 | ordinary | lex | 10 | 0 | 0 | 360 | 32/32 | yes |
| 6 | ordinary | revlex | 0 | 30 | 10 | 30 | 3/32 | **no** |
| 6 | ordinary | seed:1 | 0 | 30 | 10 | 30 | 0/32 | **no** |
| 6 | ordinary | seed:2 | 0 | 30 | 10 | 30 | 0/32 | **no** |
| 6 | ordinary | seed:3 | 1 | 27 | 9 | 63 | 0/32 | **no** |
| 6 | ordinary | seed:4 | 0 | 30 | 10 | 30 | 0/32 | **no** |
| 6 | ordinary | seed:5 | 0 | 30 | 10 | 30 | 0/32 | **no** |
| 6 | ordinary | seed:6 | 1 | 27 | 9 | 63 | 0/32 | **no** |
| 6 | ordinary | seed:7 | 0 | 30 | 10 | 30 | 0/32 | **no** |
| 6 | ordinary | seed:8 | 0 | 30 | 10 | 30 | 0/32 | **no** |
| 6 | ordinary | seed:9 | 1 | 27 | 9 | 63 | 0/32 | **no** |
| 6 | ordinary | seed:10 | 1 | 27 | 9 | 63 | 0/32 | **no** |
| 6 | final | lex | 10 | 0 | 0 | 5760 | 564/564 | yes |
| 6 | final | revlex | 0 | 50 | 10 | 50 | 5/564 | **no** |
| 6 | final | seed:1 | 0 | 50 | 10 | 50 | 0/564 | **no** |
| 6 | final | seed:2 | 0 | 50 | 10 | 50 | 0/564 | **no** |
| 6 | final | seed:3 | 0 | 50 | 10 | 50 | 0/564 | **no** |
| 6 | final | seed:4 | 0 | 50 | 10 | 50 | 0/564 | **no** |
| 6 | final | seed:5 | 0 | 50 | 10 | 50 | 0/564 | **no** |
| 6 | final | seed:6 | 1 | 45 | 9 | 621 | 0/564 | **no** |
| 6 | final | seed:7 | 0 | 50 | 10 | 50 | 0/564 | **no** |
| 6 | final | seed:8 | 0 | 50 | 10 | 50 | 0/564 | **no** |
| 6 | final | seed:9 | 0 | 50 | 10 | 50 | 0/564 | **no** |
| 6 | final | seed:10 | 0 | 50 | 10 | 50 | 0/564 | **no** |

Runtime: 24 min 9 s wall on one core for the whole log, with a peak of 8.3 GB (final $L=7$: 807 s; final $L=6$: 469 s; dummy rows: 148 s). Another run was going at the same time. A second, independent run reproduced density2_ties.log byte for byte.

`density2.py`, `reach_fastrefine.py` and their logs are unchanged. [Checker](density2_ties.py) · [Output](density2_ties.log) · [DENSITY2](DENSITY2.md) · [DENSITY helper device](DENSITY.md)

## [open]

The repaired layout is analysed only for the census update rules with arbitrary choices within a rule. Whether some host at these parameters gives $t\ge cm$ disjoint obstructions is still open, as in DENSITY2.
