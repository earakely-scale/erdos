# Where the block constructions stop (Erdős #530, BOUND part P4)

[DENSITY](DENSITY.md) packs $t=\Theta(m^{3/4})$ isolated five-wheels and [DENSITY2](DENSITY2.md) / [DENSITY2_TIES](DENSITY2_TIES.md) pack $t=\Theta(m^{19/24}(\log m)^{-1/3})$, with $m=\sqrt M$ and $L=\lceil m^{1/8}\rceil$. This note asks whether such hosts can reach $t=\Omega(m)$.

- **[paper proof]** In every *block layout* (defined below) the final refinement has
  $$n\le\max\Bigl(\sqrt{12M/b}\,(1+o(1)),\ \bigl(16M(V+2\Delta T')\bigr)^{1/3}(1+o(1))\Bigr)$$
  live sites in the $b$ blocks with at least $2\Delta+2$ sites each. Blocks with at most $\sigma$ sites hold $t=O\bigl((\sigma^2(T+\sigma^2)M)^{1/3}\bigr)$ wheels. At $L=\lceil m^{1/8}\rceil$ both tables have $(MV)^{1/3}=\Theta(m^{19/24})$ and $(MT)^{1/3}=\Theta(m^{3/4})$.
- So DENSITY2 is optimal among block layouts up to its $(\log m)^{1/3}$ factor, and DENSITY is optimal among layouts with bounded blocks. Its shape count is tight: in the helper-free DENSITY rows the largest nonedge pair has exactly $T-1$ alive cross four-sets (log).
- **[paper proof]** A block layout with $t\gg m^{19/24}$ wheels needs $b=O(m^{5/12})$ large blocks that are *near-Sidon*: each has at most $6W_j$ nonedge pairs, where $W_j$ is its width. Each such block has $n_j\le\sqrt{12W_j}+O(1)$ sites.
- **[open]** Can one near-Sidon block carry $\Theta(n_j)$ isolated wheels? The edge lengths must then be rich in Schur triples ($s,s',s'-s$ all edge lengths), and every other difference has to be almost unique. Plain four-set counting cannot exclude $t=\Theta(m)$: a live set with $O(nV)$ alive four-sets can have $n$ up to $(2\sqrt2+o(1))m$, the Sidon barrier.
- **[exact computation]** `density3_check.py` checks every inequality of the proof exactly on eleven accepted host rows: DENSITY, DENSITY2 and DENSITY2_TIES, for both tables.

## Block layouts

A **block layout** is a host
$$C=\bigcup_{j}\bigl(R\cdot a_j+B_j\bigr),\qquad B_j\subseteq[0,W_j],\quad R>2\max_j W_j,$$
where the indices $a_j$ form a Sidon set with doubles. We also assume that, in the final state:

- (H1) every edge has both ends in one block;
- (H2) the transcript creates no triples (no rule-5 Yes), so a four-set is alive exactly when its four sites are live and none of its six pairs is an edge;
- (H3) every edge pair has initial load at most $T'$.

DENSITY uses one block per copy. DENSITY2 and DENSITY2_TIES use one block per pool, placed at Erdős–Turán indices with $R=2s_{k-1}W_0+1$. All three satisfy (H1)–(H3), with $T'<T$ for DENSITY2_TIES and DENSITY's helper version, and $T'\le T+O(K)$ for lex DENSITY2.

**Lemma 1 (four-sets across blocks).** Let $x_\ell=Ra_\ell+y_\ell$ with $x_1+x_2=x_3+x_4$. Then $R(a_1+a_2-a_3-a_4)\in[-2W,2W]$, so $a_1+a_2=a_3+a_4$, and hence $\{a_1,a_2\}=\{a_3,a_4\}$. A four-set therefore lies in one block, or it has two sites $x_1,x_3$ in block $i$ and two sites $x_2,x_4$ in block $j\ne i$ with $x_1-x_3=x_4-x_2$. In the second case its four other pairs join different blocks. By (H1) and (H2) it is alive exactly when its two within-block pairs are nonedges. $\square$

Let $U$ be the final live set with $n=|U|$ and $E$ the final edge set. Write $r_j(\delta)$ for the number of nonedge pairs of $U$ inside block $j$ with difference $\delta>0$. Put $R(\delta)=\sum_jr_j(\delta)$, $N=\sum_\delta R(\delta)$ and $W=\max W_j$. Let $Q_a$ be the number of alive four-sets and $Q_d$ the number of dead four-sets of $U$.

**Lemma 2 (terminal loads).** At termination rules 4 and 5 are ineligible. So every pair has alive load below $T$, every live site has alive load below $V$, and $4Q_a=\sum_v\mathrm{load}(v)<nV$. By (H3), $Q_d\le|E|\,T'$, since a dead four-set of $U$ contains an edge and was a four-set at the start. $\square$

**Lemma 3 (the inequality).**
$$\frac{N^2}{W}\ \le\ \sum_\delta R(\delta)^2\ \le\ 3N+4Q_a+4Q_d\ <\ 3N+nV+4|E|T'.$$

*Proof.* The left inequality is Cauchy–Schwarz over $\delta\in[1,W]$. Expand $\sum_\delta R^2=\sum_j\sum_\delta r_j^2+\sum_{i\ne j}\sum_\delta r_ir_j$.

- *Cross terms.* An ordered pair of nonedges with equal difference, one in block $i$ and one in block $j\neq i$, is an alive four-set by Lemma 1. Each such four-set arises from exactly the two orders $(i,j)$ and $(j,i)$, so the cross sum is $2Q_a^{\times}$.
- *One block.* The diagonal contributes $N_j$. Two distinct pairs sharing a site form a 3-AP, and each pair has at most two such partners. Two disjoint pairs form a four-set in which they are a difference pairing. A four-set $w<x<y<z$ has exactly two difference pairings, $(w,x),(y,z)$ and $(w,y),(x,z)$, so it gives at most four ordered pairs.

Summing, the expansion is at most $3N+4Q_a^{\rm in}+4Q_d+2Q_a^{\times}\le 3N+4Q_a+4Q_d$. Lemma 2 finishes the proof. $\square$

**Theorem A (large blocks).** Suppose each of the $b$ blocks considered has at least $2\Delta+2$ live sites. Lemma 3 applies to any subcollection of blocks. Then
$$n\le\max\Bigl(\sqrt{12M/b},\ \bigl(16M(V+2\Delta T')\bigr)^{1/3}\Bigr)(1+o(1)).$$

*Proof.* Two facts set up the cases.

- By Cauchy–Schwarz, $N\ge\sum_j\binom{n_j}2-|E|\ge n^2/(2b)-(\Delta+1)n/2\ge n^2/(4b)$.
- A Sidon set of $b$ integers spans at least $(1-o(1))b^2$, so $M\ge R\cdot\mathrm{span}(a)\ge 2Wb^2(1-o(1))$.

Put $X=nV+4|E|T'\le n(V+2\Delta T')$.

- If $3N\ge X$, Lemma 3 gives $N\le 6W$. Then $n^2\le24bW\le12M/b\,(1+o(1))$.
- Otherwise $N^2\le2XW$. Then $n^4/(16b^2)\le2n(V+2\Delta T')W$, so $n^3\le32b^2W(V+2\Delta T')\le16M(V+2\Delta T')(1+o(1))$. $\square$

**Theorem B (small blocks).** Suppose every block has at most $\sigma$ live sites and every wheel lies in one block. Then
$$t^3\le\sigma^2\bigl(T+\sigma^2/2\bigr)M/360\,(1+o(1)).$$

*Proof.* Take a nonedge pair in block $i$ with difference $\delta$. Its alive cross four-sets number $R(\delta)-r_i(\delta)$ by Lemma 1, and Lemma 2 makes this at most $T-1$. So $R(\delta)\le T+\sigma^2/2$. Each wheel has five rim nonedges inside its block, so $N\ge5t$, and $W\ge5t/(T+\sigma^2/2)$. Also $b\ge 6t/\sigma$, and $M\ge2b^2W(1-o(1))$. $\square$

## Exponents at $L=\lceil m^{1/8}\rceil$

| table | $T$ | $V$ | $T'$ | Theorem A, second term | Theorem B ($\sigma=O(1)$) |
|---|---|---|---|---|---|
| ordinary | $L^2$ | $L^3$ | $\le T+O(L)$ | $\Theta((ML^3)^{1/3})=\Theta(m^{19/24})$ | $O((ML^2)^{1/3})=O(m^{3/4})$ |
| final | $16L^2$ | $1024L^3$ | $\le T+O(L)$ | $\Theta(m^{19/24})$ | $O(m^{3/4})$ |

The inequality that fixes $19/24$ is Lemma 3 together with $M\ge2Wb^2$. It combines three facts:

1. Cross-block equal-difference pairs of nonedges are alive four-sets (Lemma 1).
2. Their number is at most $nV/2$ at termination (Lemma 2).
3. Cauchy–Schwarz over the at most $W$ differences inside a block.

DENSITY2 has $b=k$ blocks of $\Theta(T)$ sites. Its blocks have $N/W\approx g/(42\log k)\to\infty$, so it is in the second case, and it attains that bound up to $(\log m)^{-1/3}$. That factor comes from the scaling primes. Beating $m^{19/24}$ with a block layout forces the first case with $\sqrt{12M/b}\gg(MV)^{1/3}$, that is $b\le12M^{1/3}V^{-2/3}=O(m^{5/12})$ near-Sidon blocks.

## [exact computation] Replays

`density3_check.py` imports density.py, density2.py and density2_ties.py unchanged and builds their hosts with the block maps above. It runs the lex refinement (density2_ties.Refiner) and asserts:

- (1) every four-set of $U$ meeting two blocks has two sites in each, and it is alive exactly when both within-block pairs are nonedges;
- (2) $\sum_\delta R^2\le3N+4Q_a+4Q_d$ and $\sum_{i\neq j}\sum_\delta r_ir_j=2Q_a^\times$, with $Q_d\le|E|\cdot$(largest initial edge load);
- (3) $4Q_a$ equals the sum of the end vertex loads, all of them below $V$;
- (4) every live pair has alive load below $T$, and $R(\delta)-r_i(\delta)\le T-1$ (Theorem B's step).

The finite rows check the lemmas. They are not used to place a construction in a branch of Theorem A: that is an asymptotic statement, and most small rows have $N\le6W$.

| host | L | table | blocks b | live n | edges | max site M | Wmax | N | S2 | Qa | Qd | alive cross four-sets | 3N+4Qa+4Qd | max cross partners / T-1 | N/Wmax | branch |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| DENSITY | 6 | ordinary | 36 | 216 | 360 | 266,774 | 31 | 180 | 6,480 | 3,150 | 6,300 | 3,150 | 38,340 | 35 / 35 | 5.806 | near-Sidon (N <= 6 Wmax) |
| DENSITY | 6 | ordinary | 72 | 432 | 720 | 36,212,454 | 1,023 | 360 | 12,960 | 6,300 | 12,600 | 6,300 | 76,680 | 35 / 35 | 0.352 | near-Sidon (N <= 6 Wmax) |
| DENSITY | 6 | final | 576 | 3456 | 5760 | 43,268,054 | 31 | 2,880 | 1,658,880 | 828,000 | 1,656,000 | 828,000 | 9,944,640 | 575 / 575 | 92.903 | dense (N > 6 Wmax) |
| DENSITY helpers | 6 | ordinary | 45 | 230 | 360 | 1,305,707 | 157 | 175 | 6,125 | 2,975 | 5,950 | 2,975 | 36,225 | 34 / 35 | 1.115 | near-Sidon (N <= 6 Wmax) |
| DENSITY2 | 6 | ordinary | 1 | 272 | 360 | 553,109 | 432,589 | 36,496 | 65,234 | 3,955 | 6,369 | 0 | 150,784 | 0 / 35 | 0.084 | near-Sidon (N <= 6 Wmax) |
| DENSITY2 | 8 | ordinary | 1 | 440 | 640 | 949,253 | 790,492 | 95,940 | 188,356 | 12,921 | 20,250 | 0 | 420,504 | 0 / 63 | 0.121 | near-Sidon (N <= 6 Wmax) |
| DENSITY2 | 8 | ordinary | 2 | 880 | 1280 | 9,911,966,930,498 | 750,383,226,412 | 191,880 | 376,712 | 25,842 | 40,500 | 0 | 841,008 | 0 / 63 | 0.000 | near-Sidon (N <= 6 Wmax) |
| DENSITY2 | 6 | final | 1 | 3624 | 5760 | 15,703,349 | 15,280,366 | 6,559,116 | 21,851,372 | 2,990,541 | 1,659,936 | 0 | 38,279,256 | 0 / 575 | 0.429 | near-Sidon (N <= 6 Wmax) |
| DENSITY2_TIES | 6 | ordinary | 1 | 286 | 360 | 2,168,462 | 2,168,461 | 40,395 | 72,913 | 5,675 | 4,783 | 0 | 163,017 | 0 / 35 | 0.019 | near-Sidon (N <= 6 Wmax) |
| DENSITY2_TIES | 8 | ordinary | 2 | 908 | 1280 | 59,486,173,728,317 | 5,407,833,975,301 | 204,382 | 408,058 | 33,368 | 34,642 | 0 | 885,186 | 0 / 63 | 0.000 | near-Sidon (N <= 6 Wmax) |
| DENSITY2_TIES | 6 | final | 1 | 3638 | 5760 | 26,732,690 | 26,732,689 | 6,609,943 | 22,273,663 | 3,119,167 | 1,587,182 | 0 | 38,655,225 | 0 / 575 | 0.247 | near-Sidon (N <= 6 Wmax) |

The log ends with "All rows satisfy (1)-(4).". In the three DENSITY rows without helpers the largest number of alive cross four-sets of a nonedge pair equals $T-1$ (35, 35 and 575), so Theorem B's shape bound is attained there.

Runtime: 3 min 6 s wall on one core with a peak of 3.6 GB. Per-row times go to stderr, so the log is deterministic. A second run reproduced density3_check.log byte for byte. [Checker](density3_check.py) · [Output](density3_check.log)

## [open]

- Hosts that are not block layouts: overlapping or interleaved pools, or a single near-Sidon block carrying $\Theta(n)$ wheels.
- Removing DENSITY2's $(\log m)^{-1/3}$. Random block placement gives $(MV)^{1/3}$ heuristically, but this is not proved.
