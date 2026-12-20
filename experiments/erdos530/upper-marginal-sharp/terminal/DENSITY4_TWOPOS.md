# DENSITY4_TWOPOS: within-pool load of two-position wheel pairs (Erdős #530, BOUND part P6n)

This note handles item (b) of [DENSITY4_PROOF](DENSITY4_PROOF.md) Part 3, for one class only: **wheel pairs at two different positions**, within their own pool. Same-position pairs (DENSITY4_WHEEL, P6m), wheel–region pairs and the cross-pool term are out of scope. The cross-pool term is only carried along as an additive budget $c_0$. The note does **not** close P6 and does **not** prove $P=O(T)$ for the layout.

- **[proved on paper]** Proposition 1 gives the exact within-pool load of a two-position wheel pair. It is a constant ($1$ or $5$), plus a gap count $N'$, a sum-representation count $r'$ and up to three 3-AP indicators of the random positions, plus the deterministic region term $\mathrm{rr}(\delta)\le20$ (DENSITY4_WR Lemma B1). No other shape occurs.
- **[exact computation]** The checker compares Proposition 1 with the four-set index of `density4_random`, imported unchanged. It covers **394,416** two-position pairs on 7 hosts ($L=6,8,10$; $k=1,2$; $P/T$ from 16 to 128), with **0 mismatches**.
- **[proved on paper]** Lemma 2 and Theorem 3 give tail bounds for $N'$, $r'$ and the two class variables under a uniform $w$-subset, by negative association. **[exact computation]** They hold at every point of an exhaustive grid ($3\le P\le12$, all $w$, all $p<p'$): 38,880 MGF checks and 53,329 tail checks, 0 failures.
- **[proved on paper]** Theorem 4: the union bound over the $36\binom w2$ two-position pairs in expectation. **For one pool the bound is $k$-free: for $T\ge1000$ (h = 3), $P\ge36T$ makes that pool's class clean with probability $\ge1/2$**, even with the worst-case region budget $\mathrm{rr}\le20$ and no cross-pool load. **For all $k$ pools at once** (union bound, per-pool bound times $k$, still counting only within-pool loads) the same holds with probability $\ge1/2$ for $P\ge36T$ and $T\ge1000+58\ln k$. So for this class alone, $P=O(T)$ suffices asymptotically, with only a $\log k$ cost in the range of $T$. **[exact computation]** At the table's sizes ($T\le100$) the bound is far too weak: it needs $P/T\approx10^3$–$10^{11}$ or fails outright (tables below; all reported least $P$ are minima over the $\lambda$ grid, i.e. upper bounds on the true least $P$ of Theorem 3's bound). It does not explain DENSITY4_RANDOM's accepted $P$, and it does not claim to.

Notation is DENSITY4_PROOF's. Pool $j$ has ruler $D=\{D_0=0<\dots<D_5=S\}$ (Sidon with doubles), slot $\sigma=2S+1$, wheel positions $\mathrm{pos}\subseteq\{0..P-1\}$ with $|\mathrm{pos}|=w$, wheel sites $\omega+\sigma p+D_x$, and region sites in $[0,\rho]$ with $\omega\ge W+\rho+1$, where $W=\sigma\max\mathrm{pos}+S$ (`make_pool`; DENSITY4_WR's position-independent $\omega$ satisfies the same inequality). Write $X(q)=[q\in\mathrm{pos}]$.

## 1. The exact load (Proposition 1)

Fix a two-position wheel pair $\alpha=(p,x)$, $\beta=(p',y)$, with $p<p'$ in pos and labels $x,y\in\{0..5\}$ ($x=y$ allowed). Let $\Delta=p'-p\ge1$, $e=D_y-D_x$, $\delta=\sigma\Delta+e>0$ and $c=p+p'$. Define

- $N'=\#\{q:\ q,q+\Delta\in\mathrm{pos},\ q,q+\Delta\notin\{p,p'\}\}$, the gap-$\Delta$ pairs that avoid $p$ and $p'$;
- $r'=\#\{q<c-q:\ q,c-q\in\mathrm{pos},\ q\notin\{p,p'\}\}$, the other representations of $c$ as a sum of two distinct positions;
- $X_1=X(p-\Delta)$, $X_2=X(p'+\Delta)$ (the two 3-APs that extend $p,p'$), and $X_m=X(c/2)$ if $\Delta$ is even, $X_m=0$ otherwise (the 3-AP with $p,p'$ at its ends);
- $\mathrm{rr}(\delta)$, the number of region–region pairs of the pool at difference $\delta$.

**Proposition 1 [proved on paper].** The number of additive four-sets of pool $j$ that contain $\{\alpha,\beta\}$ is
$$\mathrm{load}_{\rm in}=\begin{cases}1+X_1+X_2+X_m+N'+2r'+\mathrm{rr}(\delta), & x\ne y,\\ 5+5X_1+5X_2+6N'+r'+\mathrm{rr}(\delta), & x=y.\end{cases}$$
For $k\ge2$ the full initial load is $\mathrm{load}_{\rm in}+\sum_{j'\ne j}r_{j'}(\delta)$ (DENSITY4_PROOF Lemma 2).

*Proof.* As in DENSITY4_WHEEL's Proposition, the load counts the pairs disjoint from $\{\alpha,\beta\}$ with difference $\delta$, plus those with sum $\Sigma=2\omega+\sigma c+D_x+D_y$. A four-set has only one additive relation, so nothing is counted twice. Pairs sharing a site with $\{\alpha,\beta\}$ would give three sites, not a four-set, so they are excluded.

*Region pairs.* A wheel–region difference is at least $\omega-\rho\ge W+1>\delta$, because $\delta$ is a wheel–wheel difference, so at most $W$. A region–region or wheel–region sum is at most $\rho+\omega+W<2\omega<\Sigma$. So the only contribution not involving two wheel sites is $\mathrm{rr}(\delta)$: region pairs at difference $\delta$, disjoint from the wheel pair by construction.

*Wheel pairs at difference $\delta$.* A wheel pair $(q,a),(q'',b)$ with $q''\ge q$ has difference $\sigma(q''-q)+D_b-D_a$, with $|D_b-D_a|\le S$. Since $\sigma=2S+1$, this is $\delta$ iff $q''-q=\Delta$ and $D_b-D_a=e$ (DENSITY4_PROOF Lemma 3).

- $x\ne y$: by Sidon with doubles, $(a,b)=(x,y)$, so the pairs are $\{(q,x),(q+\Delta,y)\}$ for the $N(\Delta)$ gap pairs $q,q+\Delta\in\mathrm{pos}$. Such a pair meets $\{\alpha,\beta\}$ only if it is the pair itself ($x\ne y$ rules out $(q,x)=\beta$ and $(q+\Delta,y)=\alpha$). The count is $N(\Delta)-1$. The gap pairs touching $p$ or $p'$ are $(p-\Delta,p)$, $(p,p')$ and $(p',p'+\Delta)$, so $N(\Delta)=1+X_1+X_2+N'$, and the count is $X_1+X_2+N'$.
- $x=y$: $e=0$, so $a=b$ is any of the 6 labels, which gives $6N(\Delta)$ pairs. Besides the pair itself, the ones meeting $\{\alpha,\beta\}$ are $\{(p',x),(p'+\Delta,x)\}$ and $\{(p-\Delta,x),(p,x)\}$, present iff $X_2=1$ or $X_1=1$. The count is $6N(\Delta)-1-X_1-X_2=5+5X_1+5X_2+6N'$.

*Wheel pairs with sum $\Sigma$.* $(q,a),(q'',b)$ has sum $2\omega+\sigma(q+q'')+D_a+D_b$, and $|D_a+D_b-D_x-D_y|\le2S<\sigma$. So the sum is $\Sigma$ iff $q+q''=c$ and $D_a+D_b=D_x+D_y$, i.e. $\{a,b\}=\{x,y\}$ as multisets (Sidon with doubles).

- $x\ne y$: the pairs are $\{(q,x),(c-q,y)\}$ for $q\in\mathrm{pos}$ with $c-q\in\mathrm{pos}$. That includes $q=c/2$ (two distinct sites of one row), and both $q$ and $c-q$ give a pair when $q\ne c-q$. The total is $2r(c)+X_m$, with $r(c)=1+r'$ counting unordered $\{q<c-q\}$ (the $1$ is $\{p,p'\}$). Only $q=p$ meets $\{\alpha,\beta\}$, and that is the pair itself. The count is $2r(c)+X_m-1=1+2r'+X_m$.
- $x=y$: the pairs are $\{(q,x),(c-q,x)\}$ with $q<c-q$ ($q=c/2$ would be a single site), $r(c)$ of them. Only $q=p$ meets the pair, and it is the pair itself. The count is $r'$.

Adding the four counts gives the formula. $\square$

**Reading it.** The position-independent floor is $1$ ($x\ne y$) or $5$ ($x=y$). The case $x=y$ is the heavy one: each extra gap-$\Delta$ pair adds 6, and each 3-AP extension of $\{p,p'\}$ adds 5. $\mathrm{rr}(\delta)$ depends only on $(\Delta,e)$ and the region, and is at most $\max(20,2(h+1))$ (DENSITY4_WR Lemma B1). It can be 20 on a two-position pair: that happens when $(S+1)\mid\delta$ and $\delta/(S+1)\in B-B$, and it does in the checked $k=1$ hosts (max rr 20).

**[exact computation]** `part1` of [density4_twopos.py](density4_twopos.py) builds each host with `density4_random.make_host` and `BlockRefiner`, imported unchanged. It takes every two-position wheel pair of every pool and compares the four-set index count `len(by_pair[pair])` with Proposition 1. Here $\mathrm{rr}$ is the direct count of the pool's region pairs at difference $\delta$, and the cross term is the direct count of other blocks' pairs at $\delta$.

| host ($L,k,P$, seed 1) | pairs | max load, $x=y$ / $x\ne y$ | max rr | max cross |
|---|---|---|---|---|
| 6, 1, 576 | 19,008 | 30 / 26 | 20 | 0 |
| 6, 1, 1152 | 19,008 | 32 / 22 | 20 | 0 |
| 6, 1, 4608 | 19,008 | 18 / 22 | 20 | 0 |
| 6, 2, 4608 | 38,016 | 23 / 21 | 4 | 20 |
| 8, 1, 2048 | 65,880 | 37 / 28 | 20 | 0 |
| 8, 1, 8192 | 65,880 | 24 / 23 | 20 | 0 |
| 10, 1, 3200 | 167,616 | 55 / 26 | 20 | 0 |

That is 394,416 pairs, **0 mismatches** (asserted). The log also has the histogram of $\mathrm{load}_{\rm in}-\mathrm{rr}$ per row. In the $x=y$ class it sits on the lattice $5+5(X_1+X_2)+6N'+r'$, with clusters at $5,11,17,23,\dots$ (steps of 6 from $N'$).

## 2. Tails (Lemma 2, Theorem 3)

Model: pos is a uniform $w$-subset of $\{0..P-1\}$. That is exactly how `make_pool` draws it (`rng.sample`); rr is bounded deterministically, so the region needs no independence assumption. For the union bound we work **conditionally on $p,p'\in\mathrm{pos}$**. Then $\mathrm{pos}\setminus\{p,p'\}$ is a uniform $(w-2)$-subset of the other $P-2$ points, its indicators are a permutation distribution, hence negatively associated (NA; Joag-Dev–Proschan 1983, Thm 2.11, as in DENSITY4_TAIL), and each point is in it with probability $\pi'=\frac{w-2}{P-2}\le\frac wP=:\pi$, each fixed pair with probability $q_2=\frac{(w-2)(w-3)}{(P-2)(P-3)}\le\frac{w(w-1)}{P(P-1)}$ for $P\ge4$. (For $P=3$ there is one point besides $p,p'$, so no pair of other points exists; $q_2$ is never used: $N'=r'=0$ identically, (1)–(2) hold trivially, and (3) is unaffected.) Put
$$\bar\mu=\frac{w(w-1)}{P},\qquad\bar\nu=\frac{w(w-1)}{2(P-1)}.$$

**Lemma 2 (component MGFs) [proved on paper].** Conditionally on $p,p'\in\mathrm{pos}$, for $s\ge0$:
1. $\mathbb E e^{sN'}\le\exp\bigl(\frac{\bar\mu}2(e^{2s}-1)\bigr)$;
2. $\mathbb E e^{sr'}\le\exp\bigl(\bar\nu(e^s-1)\bigr)$;
3. $\mathbb E e^{s(X_1+X_2)}\le\exp(2\pi(e^s-1))$ and $\mathbb E e^{s(X_1+X_2+X_m)}\le\exp(3\pi(e^s-1))$.

*Proof.* (1) is DENSITY4_TAIL Lemma 2 applied to the gap-$\Delta$ pairs avoiding $p,p'$. Its families $A$, $B$ (by the parity of $\lfloor q/\Delta\rfloor$) stay pairwise disjoint after pairs are removed. There are at most $P-1$ pairs, each present with probability $q_2$, so the mean is at most $\bar\mu$. (2) The pairs $\{q,c-q\}$, $q<c-q$, are pairwise disjoint, since $q$ determines its partner. So the products $X(q)X(c-q)$ are NA (Joag-Dev–Proschan P6), and $\mathbb E e^{sr'}\le(1+q_2(e^s-1))^n$ with $n\le P/2$ pairs; and $nq_2\le\frac P2\cdot\frac{w(w-1)}{P(P-1)}=\bar\nu$. (3) The points $p-\Delta$, $p'+\Delta$, $c/2$ are distinct and differ from $p,p'$, so these are at most three NA indicators of probability $\pi'\le\pi$. $\square$

Let $Z_=:=5X_1+5X_2+6N'+r'$ and $Z_{\ne}:=X_1+X_2+X_m+N'+2r'$, so $\mathrm{load}_{\rm in}=5+Z_=+\mathrm{rr}$ or $1+Z_{\ne}+\mathrm{rr}$.

**Theorem 3 (tails) [proved on paper].** Conditionally on $p,p'\in\mathrm{pos}$, for every $\theta>0$ and $\lambda\ge0$,
$$\Pr[Z_=\ge\theta]\le\exp\Bigl(-\lambda\theta+\tfrac13\bigl[2\pi(e^{15\lambda}-1)+\tfrac{\bar\mu}2(e^{36\lambda}-1)+\bar\nu(e^{3\lambda}-1)\bigr]\Bigr),$$
$$\Pr[Z_{\ne}\ge\theta]\le\exp\Bigl(-\lambda\theta+\tfrac13\bigl[3\pi(e^{3\lambda}-1)+(\tfrac{\bar\mu}2+\bar\nu)(e^{6\lambda}-1)\bigr]\Bigr).$$

*Proof.* $N'$, $r'$ and the $X$'s are functions of overlapping sets of indicators, so they are not jointly NA. Hölder with three exponents $3$ gives $\mathbb E e^{\lambda(U+V+W)}\le\prod(\mathbb E e^{3\lambda U})^{1/3}\cdots$. Apply Lemma 2 to $U=5(X_1+X_2)$, $V=6N'$, $W=r'$ (resp. $X_1+X_2+X_m$, $N'$, $2r'$), then Markov. $\square$

The script takes the minimum over $\lambda\in\{0.0005,0.001,\dots,2\}$; every grid value is a valid bound.

**[exact computation]** `part2` enumerates, for every $3\le P\le12$, every $p<p'$ and every subset of the other $P-2$ points (so every $w$), the exact joint law of $(N',r',X_1,X_2,X_m)$. It asserts Lemma 2's three bounds at $s\in\{0.01,0.03,0.1,0.3\}$ (38,880 checks) and Theorem 3 at every integer $\theta\ge1$ up to the maximum of $Z$ (53,329 checks). **0 failures.** The tightest case with $0<\Pr<1$ has bound/probability $1.0040$, at $(P,w,p,p')=(12,7,0,1)$, $x=y$, $\theta=1$.

## 3. The union bound (Theorem 4)

Fix one pool. A non-mark pair is bad if its load is $\ge T$. Give the region term a budget $r_0$ (always $r_0=20$ is safe for $h\le9$, by DENSITY4_WR B1) and the cross-pool term a budget $c_0$ (handled by DENSITY4_TAIL / DENSITY4_WR, not here). If no two-position pair has $Z_=\ge T-5-r_0-c_0$ or $Z_{\ne}\ge T-1-r_0-c_0$ (according to its labels), then no two-position pair of the pool has $\mathrm{load}_{\rm in}\ge T-c_0$.

**Theorem 4 [proved on paper].**
(a) $$\mathbb E\#\{\text{two-position pairs with }\mathrm{load}_{\rm in}\ge T-c_0\}\le\binom w2\Bigl(6\,\beta_=(T-5-r_0-c_0)+30\,\beta_{\ne}(T-1-r_0-c_0)\Bigr),$$
where $\beta_=,\beta_{\ne}$ are Theorem 3's bounds. This holds because $\sum_{p<p'}\Pr[p,p'\in\mathrm{pos}]=\binom P2\frac{w(w-1)}{P(P-1)}=\binom w2$, and each position pair carries 36 ordered label pairs (6 with $x=y$, 30 with $x\ne y$). The bound involves neither $k$ nor anything outside pool $j$.

(b) Let $h=3$ ($w=T-3$), $r_0=20$, $c_0=0$, $P\ge36T$ and $T\ge1000$. Then the expectation in (a) is $\le\frac12$. So, **for one fixed pool**, with probability $\ge\frac12$ no two-position wheel pair of that pool has within-pool load $\ge T$, even when rr takes its maximum.

(c) **All $k$ pools simultaneously.** Summing (a) over the pools multiplies the right-hand side by $k$ (still only within-pool loads; the cross-pool term stays in $c_0$). Under (b)'s hypotheses with $T\ge1000+58\ln k$ the sum is $\le\frac12$, so with probability $\ge\frac12$ no two-position wheel pair of **any** pool has within-pool load $\ge T$.

*Proof of (b).* With $P\ge36T$: $\pi\le\frac1{36}$, $\frac{\bar\mu}2\le\frac T{72}$, and $\bar\nu\le\frac{T}{72}\frac P{P-1}\le1.001\frac T{72}$. Take $\lambda=\frac1{36}$ in both bounds of Theorem 3:
$$\beta_=(T-25)\le e^{0.704017-0.019420\,T},\qquad\beta_{\ne}(T-21)\le e^{0.585747-0.026098\,T}\le e^{0.704017-0.019420\,T}.$$
So the expectation is at most $36\binom w2e^{0.704017-0.019420T}\le18T^2e^{0.704017-0.019420T}$. The function $g(T)=0.019420T-0.704017-\ln(18T^2)$ increases for $T>2/0.019420\approx103$, and $g(1000)=2.01>0$. Hence the expectation is $\le e^{-g}\le e^{-2.01}\le\frac12$ for $T\ge1000$. For (c): for $T\ge1000$, $g'(T)=0.019420-2/T\ge0.01742$, so $g(T)\ge2.01+0.01742(T-1000)\ge\ln2+\ln k$ once $T\ge1000+\ln k/0.01742$, and $1/0.01742<58$; then $k\,e^{-g}\le\frac12$. $\square$ (`part4` recomputes these constants, asserts $g(1000)>\ln2$ and the slope, and checks the closed form against the numerically optimised bound at $T=1000,1600,6400$.)

In the ordinary table ($T=L^2$) that is $L\ge32$. With $c_0=T/2$ for the cross term the same argument works with larger constants (only $\theta\approx T/2$ changes). This is not written out here.

**Values [exact computation, `part3` of the log].** The least integer $P$ at which (a) gives $\le\frac12$ ("–": not reached by $P=10^{13}$):

| $L$ | $T$ | $w$ | accepted $P$ in DENSITY4_RANDOM ($k=1,2,4[,8]$) | $r_0=0,c_0=0$ | $r_0=20,c_0=0$ | $r_0=20,c_0=T/2$ |
|---|---|---|---|---|---|---|
| 4 | 16 | 13 | – | $1.2\cdot10^{12}$ | – | – |
| 5 | 25 | 22 | – | $5.9\cdot10^8$ | – | – |
| 6 | 36 | 33 | 4608, 4608, 9216, 9216 | $1.4\cdot10^7$ ($4.0\cdot10^5T$) | – | – |
| 8 | 64 | 61 | 8192, 65536, 32768 | 451,428 ($7054T$) | $1.6\cdot10^7$ | – |
| 10 | 100 | 97 | 12800, 51200, 204800 | 100,539 ($1005T$) | 384,816 ($3848T$) | $4.2\cdot10^{10}$ |

For larger $T$ ($r_0=20$, $c_0=0$) the least $P/T$ is $58.9$ ($T=400$), $17.6$ ($1600$), $10.6$ ($6400$) and $8.4$ ($25600$).

The table above is **per pool** (target $\frac12$ for one pool). **Simultaneous over $k$ pools [exact computation, `part5`]**: target $\frac1{2k}$ per pool, $r_0=20$, $c_0=0$, least $P$ on the $\lambda$ grid:

| $L$ | $T$ | $k=1$ | $k=2$ | $k=4$ | $k=8$ |
|---|---|---|---|---|---|
| 8 | 64 | 15,581,349 | 29,543,015 | 56,016,390 | 106,211,493 |
| 10 | 100 | 384,816 | 536,776 | 748,647 | 1,044,191 |

For example, at $L=10$, $k=4$ the one-pool $P=384{,}816$ gives a summed bound of $1.99999$, not $\le\frac12$. For large $T$ the $k$-cost is small: least $P/T$ for $k=1,4,16,64$ is $17.61,18.48,19.36,20.26$ at $T=1600$ and $10.64,10.84,11.04,11.24$ at $T=6400$.

**Reading the table [heuristic, plus the exact rows of §1].** At table sizes the bound is useless. Two things cost the most. First, Hölder's factor 3 in the exponents. Second, the worst case $r_0=20$, which together with the $x=y$ floor $5+5X_1+5X_2$ leaves $\theta=T-25$ for $Z_=$, only 11 at $L=6$. The measured loads at layout seed 1 are below $T$: §1's hosts at the accepted $P$ ($L=6$, $k=1,2$; $L=8$, $k=1$) give max 22–24, and DENSITY4_RANDOM logs $\le25$. So at seed 1 and $L\le10$ this class is not what forces $P$ (DENSITY4_WHEEL: the same-position class is). **This is seed-dependent, and there is an exception.** DENSITY4_WHEEL's $k=1$ seed sweep has $L=6$, seed 2, $P=814$: same-position is clean there (max 35), but 12 pairs are bad and all 12 are two-position pairs (max load 38 vs $T=36$), so this class sets $P_{\rm all}=1629$ for that seed. At $L=6$ seed 5 ($P=576,1152$) this class also has bad pairs (max 37), although same-position is bad there too. The point of Theorem 4 is the asymptotics: **this class needs only $P=O(T)$, with no $\log$ and no $k$.** That is unlike the same-position class under random positions, which needs $P\asymp w^{5/2}$ (DENSITY4_WHEEL).

## Claims

- [proved on paper] Proposition 1 (the exact within-pool load), Lemma 2, Theorems 3 and 4, for a uniform $w$-subset pos, which is how `make_pool` draws it.
- [exact computation] Proposition 1 on 394,416 pairs of 7 hosts, 0 mismatches. Lemma 2 and Theorem 3 on the exhaustive $P\le12$ grid, 0 failures. The $P$ table and the Part 4 constants.
- [heuristic] That this class does not bind at $L\le10$ for layout seed 1 (measured loads; the bound does not say so). It is not true for every seed: at $L=6$, $k=1$, seed 2, $P=814$ it is the only class with bad pairs (DENSITY4_WHEEL).
- [proved on paper] Theorem 4(b) is a per-pool statement with probability $\ge\frac12$; 4(c) is the simultaneous version over $k$ pools ($T\ge1000+58\ln k$). The $k$-pool $P$ table is [exact computation].
- [open] The cross-pool budget $c_0$, for which only DENSITY4_TAIL's $O(kT)$ bound under worst-case $H$ exists. The wheel–region class (Part 3(b) of DENSITY4_PROOF). Whether a sharper (non-Hölder) bound reaches the table's $P$. $P=O(T)$ for the whole layout, which still fails for random positions through the same-position class.

## Reproducing

`python3 -IB density4_twopos.py > density4_twopos.log` (assertions on). **22 s wall on one core, peak RSS 127 MB.** Per-host times go to stderr, so the log is deterministic. Two runs gave byte-identical logs (sha256 `2bde5368…`). No other script or log is changed. Runtime is dominated by `part1`'s four-set index (L = 10 host) and `part2`'s exhaustive enumeration.
