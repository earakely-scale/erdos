# DENSITY4_CQ: the within-pool wheel–region weights satisfy $c_q\le2$ (Erdős #530, BOUND part P6α)

[DENSITY4_WRIN](DENSITY4_WRIN.md) (P6o) writes the within-pool load of a wheel–region pair $\pi=\{r,x\}$, $x=\omega+\sigma p+d$, as $F+Y$ with $Y=\sum_{q\ne p}c_q[q\in\mathrm{pos}]$. Its Lemma 1(2) proves $c_q\le12$, and it leaves $c_q\le2$ **[open]** (measured max 2 on 7 hosts). This note closes that question.

- **[proved on paper]** Theorem 1: $c_q\le2$ for every $q$, every wheel–region pair and every pool built by `make_pool` (DENSITY4_RANDOM) or `make_pool_fixed` (DENSITY4_WR), for any $S$, any $h\ge0$ ($h=0$ by Theorem 1′), any ruler $D$ and any region index set $A$ that is Sidon with doubles. No property of $\mathrm{pos}$ is used. The constant 2 is attained, so it is best possible.
- **[proved on paper]** Corollary 2: WRIN's Lemma 2, Theorem 3 and Corollary 4 hold with $c=2$ in place of $12$: the Chernoff exponent is $t/2$, not $t/12$.
- **[exact computation]** On 3,461,760 wheel–region pairs (the 7 WRIN hosts, greedy $L=6$, $P=9216$ at every $k=2,\dots,16$, 3 extra layout seeds of greedy $k=8$ and of WRIN's $L=6$ $k=4$ host, 12 random pools with $h\in\{1,2,4,6\}$, $S\in\{12,31,60\}$, and the $h=0$ fixtures: `make_host` $L=6,8,10$, $k=1$ hosts and random pools with $S\in\{12,31,60\}$), every $c_q$ (in range or not) is computed twice, by WRIN's `formula` and by Lemma 1's window count. They agree, and the largest value is **2**. The recomputed $P/T$ table is below.

Notation is WRIN's: pool ruler $D=\{0=d_0<\dots<d_5=S\}$, $\sigma=2S+1$, helper step $s_h=S+1$, $\mathrm{pos}\subseteq\{0..P-1\}$, region $\mathrm{Reg}$, $n_R=20(h+1)$.

## Hypotheses used

`make_pool` and `make_pool_fixed` build the region as follows (DENSITY4_WR §3). $B=\{B_0=0<B_1<\dots<B_h\}$ with $B_i=2q i+(i^2\bmod q)$, $q$ the least prime $\ge h+1$. Then $c=s_hB_h$, $\mathrm{bw}=S+2c$, $\mathrm{Rr}=2\mathrm{bw}+1$, and record $e$ ($0\le e<10$) is $\mathrm{Rr}A_e+c+\tau_e$ with $\tau_e=\{-s_hB_i\}_i\cup\{\ell_e+s_hB_i\}_i$, $\ell_e\in[1,S]$. The proof uses only:

- **(H1)** $\mathrm{Reg}=\bigcup_e(\mathrm{Rr}A_e+c+\tau_e)$ as above, so every offset lies in $[-c,S+c]$. Write $u_e=\mathrm{Rr}A_e+c$ for the lower mark endpoint, so the mark is $\{u_e,u_e+\ell_e\}$.
- **(H2)** (for $h\ge1$) $\mathrm{Rr}>3S+3c$. This holds because $\mathrm{Rr}=2S+4c+1$ and $c=(S+1)B_h\ge S+1$ when $h\ge1$.
- **(H3)** $B$ is Sidon with doubles and $B_0=0$. So $B_j\ne2B_i$ for $1\le i<j$, since $B_j+B_0=B_i+B_i$ would be a second representation.
- **(H4)** $A$ is Sidon with doubles (`draw_region` asserts it). So $A_x+A_y=2A_z$ forces $x=y=z$.

For $h=0$ (which `make_pool` accepts) (H2) fails: $B=\{0\}$, $c=0$ and $\mathrm{Rr}=2S+1=\sigma$. Each record is then the bare mark $\{\sigma A_e,\sigma A_e+\ell_e\}$. This case is **(H0)** and is handled by Theorem 1′.

The script asserts (H1), (H3), (H4) and either (H2) ($h\ge1$) or (H0) ($h=0$) on every pool it scans.

## Proof

**Lemma 1 (window form) [proved on paper].** Fix the pair $(r,x)$, $x=\omega+\sigma p+d$, and $q\ne p$. Put $s=\mathrm{sign}(q-p)$, $\Delta=|q-p|$ and $G=\{\sigma\Delta+s(d'-d):d'\in D\}$. Then
$$c_q=|\mathrm{Reg}\cap(r+G)|+|\mathrm{Reg}\cap(r-G)|.$$
$G\subseteq[\sigma\Delta-S,\sigma\Delta+S]\subseteq[S+1,\infty)$, so $r+G$ lies above $r$, $r-G$ lies below $r$, and each lies in an interval of length $S$.

*Proof.* By WRIN Proposition 1, $c_q$ counts the $r'\in\mathrm{Reg}\setminus\{r\}$ (for the $s$ fixed by $q$) whose $g=|r'-r|=\sigma\Delta_g+e_g$ has $\Delta_g=\Delta$ and $d+se_g\in D$. Writing $d+se_g=d'$, this says $g=\sigma\Delta+s(d'-d)$ with $d'\in D$, and $|s(d'-d)|\le S$, so this is the unique decomposition of $g$. So the condition is exactly $g\in G$, that is $r'\in r+G$ or $r'\in r-G$. $\square$

**Lemma 2 (short windows) [proved on paper].** A set of region sites of diameter $\le S$ has at most 2 elements, and if it has 2 they are one record's mark $\{u_e,u_e+\ell_e\}$.

*Proof.* This is the argument of WRIN Lemma 1(1). Sites of different records differ by at least $\mathrm{Rr}-\mathrm{bw}=\mathrm{bw}+1>S$. In one record, same-side sites differ by $s_h|B_i-B_j|\ge S+1$, and opposite-side sites by $\ell_e+s_h(B_i+B_j)$, which is $\le S$ only for $i=j=0$. With 3 sites every pair would be a mark, which is impossible. $\square$

**Theorem 1 [proved on paper].** Under (H1)–(H4), $c_q\le2$ for every $r\in\mathrm{Reg}$, $d\in D$, $p$ and $q$.

*Proof.* By Lemmas 1 and 2 each window contributes at most 2. So $c_q\ge3$ would need one window $r+\varepsilon G$ ($\varepsilon=\pm1$) to contain a mark $\{u,u+\ell\}$ of some record $e_1$, and the other window $r-\varepsilon G$ to contain a region site $r'$. Then for each mark endpoint $a\in\{u,u+\ell\}$ there are $d_a,d''\in D$ with $a=r+\varepsilon(\sigma\Delta+s(d_a-d))$ and $r'=r-\varepsilon(\sigma\Delta+s(d''-d))$. Adding the two,
$$a+r'-2r=\varepsilon s(d_a-d'')\in[-S,S].\tag{$*$}$$
Write $r=u_{e_3}+t$ and $r'=u_{e_2}+t'$ with offsets $t,t'\in[-c,S+c]$ (H1). Then $u+r'-2r=\mathrm{Rr}\,m+(t'-2t)$ with $m=A_{e_1}+A_{e_2}-2A_{e_3}$, and $|t'-2t|\le2S+3c$. If $m\ne0$ then $|u+r'-2r|\ge\mathrm{Rr}-2S-3c>S$ by (H2), contradicting $(*)$. So $m=0$, and (H4) gives $e_1=e_2=e_3=:e$. All four sites lie in record $e$; put $u=u_e$ and $\ell=\ell_e$.

- $\varepsilon=+1$: the mark lies above $r$ and $r'$ lies below $r$. The sites of record $e$ below $u$ are the left helpers, so $r=u-s_hB_i$ and $r'=u-s_hB_j$ with $1\le i<j$. Then $(*)$ for $a=u$ reads $s_h(2B_i-B_j)\in[-S,S]$, and since $s_h=S+1$ this forces $B_j=2B_i$, contradicting (H3).
- $\varepsilon=-1$: the mark lies below $r$ and $r'$ lies above $r$. Then $r=u+\ell+s_hB_i$ and $r'=u+\ell+s_hB_j$ with $1\le i<j$. Now $(*)$ for $a=u+\ell$ reads $s_h(B_j-2B_i)\in[-S,S]$, so again $B_j=2B_i$, a contradiction. $\square$

**Theorem 1′ ($h=0$) [proved on paper].** Under (H0), (H1) and (H4), $c_q\le2$ for every $r$, $d$, $p$ and $q\ne p$.

*Proof.* Every site is $\sigma A_e+t$ with $t\in\{0,\ell_e\}\subseteq[0,S]$. Let $r=\sigma A_e+t$ and let $r'=\sigma A_{e'}+t'$ be a site in $r+\varepsilon G$. Then $r'-r=\sigma(A_{e'}-A_e)+(t'-t)$ with $|t'-t|\le S$. By Lemma 1, $r'-r\in\varepsilon[\sigma\Delta-S,\sigma\Delta+S]$. Since $\sigma=2S+1$, the integer nearest to $(r'-r)/\sigma$ is unique, so $A_{e'}-A_e=\varepsilon\Delta\ne0$. Suppose both windows held sites, from records $e'$ ($\varepsilon=+1$) and $e''$ ($\varepsilon=-1$). Then $A_{e'}+A_{e''}=2A_e$ with $e'\ne e$, contradicting (H4). So only one window is nonempty. All its sites belong to the single record $e'$ with $A_{e'}=A_e+\varepsilon\Delta$ ($A$ is injective), and that record has 2 sites. $\square$

The value 2 is attained on every scanned host, for example by a mark in one window and nothing in the other. Part 1's histograms show at least 971 in-range $(\text{pair},q)$ with $c_q=2$ on each of the 46 layouts. So no smaller constant holds.

**Corollary 2 [proved on paper, under WRIN's uniform-positions model].** WRIN Lemma 2 holds with $c=2$: $\Pr[Y\ge t]\le(e\bar\mu/t)^{t/2}$. WRIN Theorem 3 holds with $(12kwn_R)^{2/\theta}$ in place of $(12kwn_R)^{12/\theta}$. Both proofs take any $c\ge\max_qc_q$, and Theorem 1 gives $c=2$. In Corollary 4 the second condition becomes $\theta\ge2\log_2(24kwn_R)$. The first condition, $\theta\ge4e(n_R-1)$, is unchanged, so the sufficient $T\ge1718$ stated there does not improve. The exact least $T$ (below) does improve.

## Recomputed table (WRIN Part 3, $h=3$, $n_R=80$)

**[exact computation, formula only]** Least $P/T$ from WRIN Theorem 3, computed by `density4_wrin.least_P` unchanged with `cmax=12` and `cmax=2` ([density4_cq.log](density4_cq.log) Part 2):

| $L$ ($T$) | $k$ | $\theta=T-2$: $c=12$ / $c=2$ | $\theta=T/2$: $c=12$ / $c=2$ |
|---|---|---|---|
| 6 (36) | 1 | 435 / 20.7 | $2.1\cdot10^4$ / 67 |
| 6 (36) | 8 | 907 / 23.4 | $8.5\cdot10^4$ / 85 |
| 8 (64) | 1 | 54 / 9.3 | 772 / 25 |
| 8 (64) | 8 | 81 / 9.9 | 1684 / 28 |
| 10 (100) | 1 | 17 / 5.3 | 128 / 13.1 |
| 10 (100) | 8 | 22 / 5.6 | 212 / 14.2 |
| 16 (256) | 1 | 3.0 / 1.84 | 10.6 / 4.0 |
| 16 (256) | 8 | 3.3 / 1.87 | 12.8 / 4.2 |
| 32 (1024) | 1 / 8 | 1.00 / 1.00 | 1.16–1.21 / 1.00 |
| 64 (4096) | 1 / 8 | 1.00 / 1.00 | 1.00 / 1.00 |

The least $T$ at which **every** $P\ge w$ satisfies Theorem 3 is computed exactly with the real threshold $\theta=T/2$ (not $\lfloor T/2\rfloor$; the $P/T$ table above has even $T=L^2$, so there the two agree). The worst case is $P=w$ (so $\bar\mu=2(n_R-1)$), with the Chernoff branch. The search starts at $T=5$: $T=4$ gives $w=1$, a one-site pool with $Y=0$ for every $P$, which is excluded. The first such $T$ is $1149$ ($c=12$) vs $913$ ($c=2$) at $k=1$, and $1608$ vs $1013$ at $k=2^{40}$ (log Part 2). The script asserts that `least_P` returns $w$ at every $T$ from there up to $+5000$, and not at $T-1$.

**Reading it.** At $L=6$ with $\theta=T/2$ the requirement drops from $P/T\approx2\cdot10^4$–$8.5\cdot10^4$ to 67–85. That is below DENSITY4_RANDOM's logged $P/T=128$–$2048$. So with $c=2$ this class is non-binding at every logged row even with half the threshold reserved for cross terms. The $\theta=T/2$ split remains a choice, not a proved allocation.

## The checker

[density4_cq.py](density4_cq.py) imports `density4_wrin` (`formula`, `least_P`), `density4_wr` (`layout_logged`, `layout_greedy`, `make_pool_fixed`) and `density4_random` unchanged.

- **Part 1.** It covers the 7 WRIN hosts ($h=3$, seed 1). These are rebuilt with `layout_logged`, and their rulers, regions (shifted) and positions are asserted equal to `make_host`'s blocks, which is what WRIN scanned. It also covers greedy $L=6$ $P=9216$ at every integer $k=2,\dots,16$, layout seeds 2–4 of greedy $k=8$ and of WRIN's $L=6$ $k=4$ $P=9216$ host, and random pools with $h\in\{1,2,4,6\}$, $S\in\{12,31,60\}$ ($P=512$, $T=40$, $k=2$). For $h=0$ it covers WRIN-style `make_host` hosts $L=6,8,10$, $k=1$ (seed 1; for $L=6$ this is `density4:6:ordinary:1:0:576:1`, with $S=31$ and $\mathrm{Rr}=63$) and random pools with $S\in\{12,31,60\}$. (`layout_logged` with $h=0$ and $k\ge2$ did not finish within 60 s, so it is not run.) For every pool it asserts (H1), (H3), (H4) and (H2) or (H0). For every $(r,d)$ it computes the $c_q$ from WRIN's `formula` and asserts each equals Lemma 1's window count and is $\le2$; $c_q$ depends on $p$ only through $q-p$, so this covers every $q$. For every wheel–region pair (every $p\in\mathrm{pos}$) it logs the histogram of in-range ($0\le q<P$) nonzero $c_q$ and of $\max_qc_q$. Result: **3,461,760 pairs, max $c_q=2$**.
- **Part 2.** The table above and the least-$T$ lines.

**Run:** `python3 -IB density4_cq.py > density4_cq.log` (assertions on). It takes **5.5–5.7 min wall on one core (≈315 s CPU, host load ≈6), with peak RSS 16.7 MB**. Per-scan times go to stderr. Two runs gave byte-identical logs (sha256 `cd91685d…`).

## Claims

- [proved on paper] Lemma 1, Lemma 2 and Theorem 1 ($c_q\le2$, best possible) under (H1)–(H4), which `make_pool`/`make_pool_fixed` satisfy for every $S$ and every $h\ge1$. Theorem 1′ covers $h=0$ under (H0), (H1) and (H4). Corollary 2 holds under WRIN's uniform-positions model.
- [exact computation] (H1)–(H4), formula = window count, and $c_q\le2$ on 3,461,760 pairs of 46 layouts ($h=0$ included); the recomputed $P/T$ and least-$T$ values (formula evaluated).
- [heuristic] None new.
- [open] (as in WRIN) the joint room with the cross-pool load of the same pair; $P=O(T)$ for the whole layout.
