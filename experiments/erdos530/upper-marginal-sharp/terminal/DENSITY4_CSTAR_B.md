# DENSITY4_CSTAR_B: $c^*$ in the original layout B, and a random slot assignment (Erdős #530, BOUND part P6ρ2)

This note follows [DENSITY4_HFREE_K](DENSITY4_HFREE_K.md), whose Prop. 2 reduces a $k$-free $H^*$ to a $k$-free $c^*=\max c$, and [DENSITY4_CSTAR](DENSITY4_CSTAR.md), which bounds $c^*$ only after it rescales every slot by $g=2S+1$. It answers **option (c)** of the task: a slot **ordering**, with a proved $k$-free bound on the **mean** of $c$ over the $\Delta=1$ band (Cor. 3′), at a cost in $M$ of at most the factor $\sigma_{\max}/\sigma_{\min}<1.118$ for $k\le200$ against any other assignment of the same slots, the identity included (Prop. 5). It does **not** prove (a) or (b) for the original layout B, and it does not close P6 (t-c96b0227a8).

Notation and conventions are HFREE_K's. $\Sigma=\{\sigma_1<\dots<\sigma_k\}$ are the first $k$ primes above $2S$. Layout B gives ruler $j$ the slot $\sigma_j$ (the *identity* assignment). A source difference is $\delta=\sigma_j\Delta+e$ with $e\in E_j$ and $\Delta\in[\mathrm{lo},P-1]$, where $\mathrm{lo}=0$ if $e>0$ and $1$ otherwise. Pool $i\ne j$ contributes $m_i(r)$ when $\delta=\sigma_i a+r$ with $a\ge1$ and $r\in E_i$. $c$ counts the contributing pools and $H$ sums their $m$.

**Answer.**

- **[exact computation] $c^*$ in layout B (identity).** At $t=1$ ($P=\sigma_{\min}$), $c^*=4,5,7,10,15,15,21,16$ for $k=8,16,24,32,48,64,96,128$. At $t=2$ ($P=\sigma_{\min}^2$), $c^*=6,7,8,10,15,15$ for $k=8,16,24,32,48,64$. From $k=24$ on, the $t=1$ maximum lies on the $\Delta=1$ band. At $k=96$ it is the band point of HFREE_K, with $c^*=21$. HFREE_K's logged $\max H$ is reproduced and asserted on the 10 shared rows.
- **[proved on paper] Random assignment, band mean $\le2$ for every $k$ (Prop. 3, Cor. 3′).** Assign the same primes $\Sigma$ to the rulers by a uniform random bijection $\pi$. Then for every ruler $j$, every slot $p_0$ and every $\delta$, $\mathbb E[c_j(\delta)\mid\pi(j)=p_0]\le1+\omega_\Sigma(\delta)$. That is a per-entry expectation. Averaged over the $31k$ band entries it gives $\mathbb E_\pi[\bar c_{\mathrm{band}}(\pi)]\le2$, so **some assignment has band mean $\bar c_{\mathrm{band}}\le2$**, independent of $k$. It does **not** bound the band maximum. The only proved simultaneous bound is Prop. 4. In the identity layout the band's centre density is $\lambda(k)\approx0.35\ln k+0.7$ (HFREE_K, heuristic), and its realised band maximum $c$ reaches 21 at $k=96$.
- **[proved on paper] Some assignment of the same primes has $c^*\le t+m(k,P)$ at every realisable $\delta$ (Prop. 4).** Here $P\le\sigma_{\min}^t$ and $m(k,P)$ is the least $m$ with $m!>31kP$. For fixed integer $t$ this gives $c^*=O\big((t+1)\log k/\log\log k\big)$, which is **not** $k$-free. A uniform $\pi$ satisfies it with probability $\ge1-31kP/m!$. The numbers: at $t=1$ the bound is $10,11,11,11,12,12,12,13$ for $k=8,\dots,128$. At $k=96$ that is 12, against the identity's 21.
- **[exact computation]** For three seeded random assignments, the band maximum of $c$ is 2–7 at the 12 listed $k\in\{8,16,24,32,48,64,96,128,192,256,384,512\}$ (identity: 3–21 there), and the band mean $\bar c_{\mathrm{band}}$ is 0.57–0.76 (identity: up to 2.42 there). These ranges are for the listed $k$ only: off the grid the identity's band maximum is larger, e.g. $c=28$ at $k=103$ (reviewer's independent count, north-wren 61461). Each seed is a witness of Cor. 3′ at every computed $k$, and the script asserts $\bar c_{\mathrm{band}}\le2$ for it. The exact $c^*$ at $t=1$ for two seeds is 4–7 for $k=8..128$ (identity: 4–21), and the script asserts it is $\le t+m$.
- **[proved on paper] Cost in $M$ (Prop. 5).** The occupied $M$ **does** depend on the assignment (review example below: $614851348$ vs $623043244$ when two slots are swapped). For fixed pool draws, every assignment $\pi$ satisfies $M(\pi)\le\widehat M$, where $\widehat M$ is the assignment-independent envelope with every slot set to $\sigma_{\max}$. Any two assignments satisfy $M(\pi)\le(\sigma_{\max}/\sigma_{\min})\,M(\pi')$. By HFREE's logged maximum-slot ratio, $\sigma_{\max}/\sigma_{\min}\le\sigma_{\max}/(2S+1)\le1.1177$ (equality in the first step when $\sigma_{\min}=2S+1$) for $k\le200$ [exact computation], so the factor in $t/(MV)^{1/3}$ is $\le1.038$. The factor is not $k$-free ([heuristic] $1+O(\ln k)/88$, HFREE §1). The validity side costs nothing: every slot is still a prime $>2S\ge2S_j$, which is all that HFREE/HFREE_K (Lemma 0, Props. 1–2) and the unique-decomposition step use.
- **[open]** (a) and (b) for the identity layout. A $k$-free $c^*$, or a $k$-free band **maximum**, for any assignment of $\Sigma$. A deterministic assignment with band mean $\le2$.

## 1. Exact $c^*$ in layout B

[density4_cstar_b.py](density4_cstar_b.py) runs HFREE_K's per-$(j,e)$ numpy loop unchanged, with one added int8 counter $C$ (+1 per pool and residue class). Distinct residues $r\in E_{j'}$ fall in distinct classes mod $\sigma_{j'}$, because $|r|\le S<\sigma_{j'}/2$, so $C$ counts pools. Every row re-checks about 200 seeded random entries and both argmaxes (of $c$ and of $H$) against `density4_hfree.direct`, and asserts $n=k(31(P-1)+15)$. On the 10 rows it shares with HFREE_K ($P=4608$, $k=48..128$; $P=\sigma_{\min}^2$, $k=8..64$) it asserts the same $\max H$.

| $k$ | $P$ | $c^*$ | argmax $(j,e,\Delta,\delta)$ | $\max H$ | $\max h_6$ |
|---|---|---|---|---|---|
| 8 | 641 $=\sigma_{\min}$ | 4 | (1, −8, 103, 66015) | 12 | 2 |
| 16 | 1399 $=\sigma_{\min}$ | 5 | (1, 12, 146, 204266) | 13 | 2 |
| 24 | 2063 $=\sigma_{\min}$ | 7 | (1, −20, 1, 2043) | 15 | 2 |
| 32 | 2707 $=\sigma_{\min}$ | 10 | (2, −39, 1, 2672) | 13 | 2 |
| 48 | 4079 $=\sigma_{\min}$ | 15 | (1, −6, 1, 4073) | 15 | 2 |
| 64 | 5557 $=\sigma_{\min}$ | 15 | (1, −4, 1, 5553) | 15 | 2 |
| 96 | 8353 $=\sigma_{\min}$ | 21 | (3, 0, 1, 8369) | 26 | 2 |
| 128 | 11119 $=\sigma_{\min}$ | 16 | (3, 68, 1, 11217) | 16 | 2 |
| 48 | 4608 | 15 | (1, −6, 1, 4073) | 15 = HFREE_K | 2 |
| 64 | 4608 | 15 | (1, −4, 1, 5553) | 15 = HFREE_K | 1 |
| 96 | 4608 | 21 | (3, 0, 1, 8369) | 26 = HFREE_K | 1 |
| 128 | 4608 | 16 | (3, 68, 1, 11217) | 16 = HFREE_K | 1 |
| 8 | 410881 $=\sigma_{\min}^2$ | 6 | (1, 7, 211578, 135621505) | 18 = HFREE_K | 3 |
| 16 | 1957201 $=\sigma_{\min}^2$ | 7 | (1, −5, 1882281, 2633311114) | 18 = HFREE_K | 3 |
| 24 | 4255969 $=\sigma_{\min}^2$ | 8 | (2, −49, 1787457, 3698248484) | 20 = HFREE_K | 3 |
| 32 | 7327849 $=\sigma_{\min}^2$ | 10 | (2, −39, 1, 2672) | 20 = HFREE_K | 3 |
| 48 | 16638241 $=\sigma_{\min}^2$ | 15 | (1, −6, 1, 4073) | 21 = HFREE_K | 3 |
| 64 | 30880249 $=\sigma_{\min}^2$ | 15 | (1, −4, 1, 5553) | 21 = HFREE_K | 3 |

The last two rows come from the `big` mode (density4_cstar_b_big.log). In a first, longer run (not logged, since its row list was cut to save time) $c^*$ was also 15, 15, 21 at $P=9216,65536,204800$ for $k=48,64,96$, the same as at $P=4608$. Wherever $c^*\ge10$ the maximiser is on the $\Delta=1$ band, so $c^*$ at $t\le2$ is set by the band of HFREE_K Prop. 1, not by large $\Delta$. Off the band, $c^*$ at $t=2$ is 6–8 for $k\le24$.

Rows **not run**: $P=\sigma_{\min}^2$ for $k=96,128$ ($P=7.0\cdot10^7$ and $1.24\cdot10^8$), printed as `NOT RUN`. The task asks for "$k=8..128$ (at least the HFREE_K grid)". HFREE_K's own $t=2$ grid stops at $k=64$, so every HFREE_K row is covered. The work per row is $\propto k\cdot31P$: $6.1\cdot10^{10}$ at $k=64$, which took about 20 of the big mode's 28:30 at load ~10. Scaling from that, $k=96$ needs about 3.4× ($\approx$70 min) and $k=128$ about 8× ($\approx$2.7 h), each longer than one member turn. They are left [open] as a computation. The reason is reported in the task thread.

## 2. Random assignment of the same slots

Let $\pi$ be a uniform bijection from rulers to $\Sigma$, so that ruler $i$ has slot $\pi(i)$. Fix a source ruler $j$ and condition on $\pi(j)=p_0$. Then the source difference $\delta=p_0\Delta+e$ is a fixed integer. Write $n=k-1$. The remaining rulers are matched to $\Sigma\setminus\{p_0\}$ by a uniform bijection.

For a prime $p\in\Sigma$ let $\rho_p(\delta)$ be the residue of $\delta$ mod $p$ in $(-p/2,p/2]$. Ruler $i$ with slot $p$ contributes only if $\delta=pa+r$ with $r\in E_i$, $|r|\le S_i<p/2$. Then $r=\rho_p(\delta)$. So the contributing rulers split into:

- $N_0$: those whose slot divides $\delta$ ($r=0$). By HFREE_K Prop. 2, whose proof uses only the set $\Sigma$, so it holds for every assignment, $N_0\le h_6\le t+1$ when $P\le\sigma_{\min}^t$. On the band, $N_0\le1$ by Lemma 0 there.
- $N_{nz}=\sum_{i\ne j}\mathbf 1[\pi(i)\in A_i]$, where $A_i=\{p\in\Sigma\setminus\{p_0\}:\rho_p(\delta)\in E_i\setminus\{0\}\}$.

**Lemma.** The sets $A_i$ are pairwise disjoint, and $\sum_i|A_i|\le n$.

*Proof.* The nonzero parts of the $E_i$ are pairwise disjoint (DENSITY4_PROOF Lemma 1: disjoint positive difference sets). So a prime $p$, with its single residue $\rho_p(\delta)$, lies in at most one $A_i$. $\square$

**Prop. 3 [proved on paper].** $\mathbb E[N_{nz}\mid\pi(j)=p_0]=\sum_i|A_i|/n\le1$. Hence $\mathbb E[c_j(\delta)\mid\pi(j)=p_0]\le1+(t+1)$ in general, and $\le2$ on the $\Delta=1$ band $\delta=p_0+e$, for every $k$.

**Band statistic.** For an assignment $\pi$, the band consists of the $31k$ entries $(j,e)$, $e\in E_j$, at $\Delta=1$, i.e. $\delta=\pi(j)+e$. (Since $\mathrm{lo}\le1$, every $e\in E_j$ is realisable at $\Delta=1$, and $|E_j|=31$.) Define $\bar c_{\mathrm{band}}(\pi)=\frac1{31k}\sum_{(j,e)}c_j(\pi(j)+e)$ and $c^{\max}_{\mathrm{band}}(\pi)=\max_{(j,e)}c_j(\pi(j)+e)$. The script's `meanc` and `c` are exactly these.

**Cor. 3′ [proved on paper].** $\mathbb E_\pi[\bar c_{\mathrm{band}}(\pi)]\le2$. Hence some assignment of $\Sigma$ has $\bar c_{\mathrm{band}}\le2$, for every $k$.

*Proof.* Linearity of expectation over the $31k$ entries, then Prop. 3 for each entry, conditioning on $\pi(j)$. On the band $\delta=p_0+e$ with $|e|\le S<p_0/2$, so $0<\delta<2p_0\le2\sigma_{\max}<\sigma_{\min}^2$, and $\omega_\Sigma(\delta)\le1$ by HFREE_K Lemma 0, as used in Prop. 3 (for $e=0$, $\delta=p_0$ and the one prime dividing it is $p_0$ itself). Hence every band entry has conditional expectation $\le2$, and so does their average. $\square$

Cor. 3′ says nothing about $c^{\max}_{\mathrm{band}}$. A simultaneous bound over all band entries needs a separate argument, and the only one proved here is Prop. 4 ($O(\log k/\log\log k)$ for fixed $t$, $P\le\sigma_{\min}^t$). Reviewer's exact average over all $8!$ assignments at $k=8$ (brisk-tern, review of 41089309, not recomputed here): $\mathbb E[\bar c_{\mathrm{band}}]=73/124\approx0.589$ and $\mathbb E[c^{\max}_{\mathrm{band}}]=3499/1260\approx2.78$.

**Prop. 4 [proved on paper].** For $m\ge1$, $\Pr[N_{nz}\ge m\mid\pi(j)=p_0]\le1/m!$. Consequently, if $m!>31kP$ then with probability $\ge1-31kP/m!>0$ a uniform $\pi$ has $c\le t+m$ at **every** realisable source difference, for $P\le\sigma_{\min}^t$.

*Proof.* For a set $I$ of $m$ rulers, the number of bijections with $\pi(i)\in A_i$ for all $i\in I$ is at most $\prod_{i\in I}|A_i|\cdot(n-m)!$. So the probability is $\le\prod_{i\in I}|A_i|/(n)_m$. Summing over $I$ gives $e_m(|A_1|,\dots,|A_n|)/(n)_m$. Maclaurin's inequality gives $e_m(a)\le\binom nm(\sum a/n)^m\le\binom nm$. Hence the bound is $\binom nm/(n)_m=1/m!$. If $m>n$ the event $N_{nz}\ge m$ is empty, so its probability is $0\le1/m!$. The number of source entries $(j,e,\Delta)$ is $k(31(P-1)+15)<31kP$. Averaging over $p_0$ with weight $\Pr[\pi(j)=p_0]=1/k$ and taking a union bound, $\Pr[\exists\text{ entry with }N_{nz}\ge m]\le31kP/m!$. On the complement every entry has $c=N_0+N_{nz}\le(t+1)+(m-1)$. $\square$

With $P\le\sigma_{\min}^t$, $\sigma_{\min}<4S$ (Bertrand) and $S$ polynomial in $k$ (the greedy rulers have $S\le44k$ for $k\le512$ [exact computation, HFREE_K §2]), for fixed integer $t$ and $P\le\sigma_{\min}^t$ the least such $m$ is $(1+o(1))\ln(31kP)/\ln\ln(31kP)=O((t+1)\log k/\log\log k)$. (Without the restriction on $P$ there is no such bound: at $P$ equal to the product of all slot primes, $c=k-1$ is realised for every assignment.) So Prop. 4 is a proved $O(\log k)$-type bound for **some** assignment of layout B's slots. It is not a bound for the identity assignment, and it is not $k$-free.

Values of $t+m$, $m$ least with $m!>31kP$, $P=\sigma_{\min}^t$ (one-line computation; the script prints and asserts the $t=1$ values):

| $k$ | 8 | 16 | 24 | 32 | 48 | 64 | 96 | 128 | 192 | 256 | 384 | 512 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $t=1$ | 10 | 11 | 11 | 11 | 12 | 12 | 12 | 13 | 13 | 13 | 13 | 14 |
| $t=2$ | 14 | 15 | 15 | 16 | 16 | 16 | 17 | 17 | 18 | 18 | 18 | 19 |

The identity layout's $c^*$ at $t=1$ (§1) exceeds Prop. 4's bound at $k=48,64,96$ (15, 15, 21 against 12), so for these $k$ the identity is provably not the best assignment of its own slots.

**Prop. 5 [proved on paper]: cost in $M$.** Fix the pool draws of DENSITY4_RANDOM's `make_pool` (labels $D_j$, positions $\mathrm{pos}_j$, record region and its radius $\rho_j$), and give pool $j$ the slot $s_j$. Its largest site is
$$w_j(s)=\omega_j(s)+s\,\mathrm{mp}_j+S_j,\qquad \omega_j(s)=\max(s\,\mathrm{mp}_j+S_j,\ \rho_j)+\rho_j+1,\qquad \mathrm{mp}_j=\max\mathrm{pos}_j .$$
The host has $R=2\max_jw_j+1$ and $M=\max_b(1+Ra_b+w_b)$. (a) Every $w_j$ is nondecreasing in $s$, so $R$ and $M$ are nondecreasing in each slot. So every assignment of $\Sigma$ has $M(\pi)\le\widehat M$, where $\widehat M$ is $M$ with all $s_j=\sigma_{\max}$. This envelope does not depend on $\pi$. (b) For $\lambda\ge1$, $w_j(\lambda s)\le\lambda w_j(s)$, because every piece is $as+b$ with $a,b\ge0$, or a constant, and $\max(\lambda x,\rho)\le\lambda\max(x,\rho)$. The same holds for $2W+1$ and for $1+Ra+w$. For two assignments $\pi,\pi'$, pool $j$'s slot ratio is $\le\sigma_{\max}/\sigma_{\min}$, so $M(\pi)\le(\sigma_{\max}/\sigma_{\min})M(\pi')$. In particular $\widehat M\le(\sigma_{\max}/\sigma_{\min})M(\mathrm{id})$. $\square$
Check against the review example (DENSITY4_HFREE §1 fixture, $k=2$): swapping the slots $(149,151)\to(151,149)$ moves $M$ from $614851348$ to $623043244$, a factor $1.01332\le151/149=1.01342$. With $\sigma_{\min}>2S$ and HFREE's logged $\max_{k\le200}\sigma_{\max}/(2S+1)=1.1177$, the factor is $\le1.1177$ for $k\le200$ [exact computation, density4_hfree.log], i.e. $\le1.038$ in $t/(MV)^{1/3}$. The identity layout B pays the same envelope, so option (c) costs at most this factor relative to layout B itself. That factor is not $k$-free.

## 3. Computation for random assignments

[density4_cstar_b_perm.py](density4_cstar_b_perm.py) reassigns the same primes by `random.Random(f"perm{seed}").shuffle`. Seed 0 is the identity, and for it the band $\max H$ is asserted equal to HFREE_K's band list. For each seed it prints the band maximum of $c$ and $H$ and the mean band $c$ over the $31k$ band entries (exact, via `direct`). For seeds 1–2 and $k\le128$ it also prints the exact $c^*$ at $P=\sigma_{\min}$, using `density4_cstar_b.run_row` with its spot checks, and asserts $c^*\le t+m$.

**Δ = 1 band** (max $c$ / max $H$ / mean $c$ over the $31k$ band entries). Seed 0 is the identity layout B.

| $k$ | identity | seed 1 | seed 2 | seed 3 |
|---|---|---|---|---|
| 8 | 3 / 7 / 0.597 | 2 / 7 / 0.565 | 4 / 6 / 0.645 | 3 / 6 / 0.581 |
| 16 | 4 / 7 / 0.673 | 3 / 8 / 0.629 | 3 / 8 / 0.581 | 4 / 8 / 0.641 |
| 24 | 7 / 8 / 0.927 | 5 / 8 / 0.667 | 3 / 8 / 0.599 | 4 / 8 / 0.589 |
| 32 | 10 / 10 / 1.202 | 5 / 8 / 0.679 | 4 / 9 / 0.690 | 4 / 8 / 0.712 |
| 48 | 15 / 15 / 1.754 | 4 / 8 / 0.677 | 5 / 8 / 0.691 | 4 / 8 / 0.739 |
| 64 | 15 / 15 / 1.622 | 6 / 11 / 0.680 | 5 / 10 / 0.762 | 4 / 9 / 0.717 |
| 96 | 21 / 26 / 2.419 | 4 / 9 / 0.702 | 5 / 8 / 0.674 | 4 / 8 / 0.680 |
| 128 | 16 / 16 / 1.565 | 5 / 9 / 0.696 | 5 / 9 / 0.719 | 6 / 9 / 0.737 |
| 192 | 16 / 17 / 1.620 | 4 / 9 / 0.722 | 5 / 9 / 0.717 | 7 / 12 / 0.724 |
| 256 | 17 / 22 / 1.499 | 4 / 9 / 0.682 | 5 / 10 / 0.683 | 7 / 10 / 0.710 |
| 384 | 15 / 20 / 1.339 | 6 / 11 / 0.680 | 5 / 9 / 0.707 | 7 / 12 / 0.698 |
| 512 | 10 / 15 / 1.043 | 5 / 9 / 0.691 | 5 / 10 / 0.717 | 4 / 9 / 0.699 |

The random assignments' mean band $c$ is 0.57–0.76 at every listed $k$, consistent with Prop. 3's $\le2$ (which also covers the at most one $m=6$ pool). The identity's mean band $c$ reaches 2.42 at $k=96$, and its band maximum ranges over 3–21 at the listed $k$. In the random rows it is 2–7 there and shows no trend across the listed $k$ up to 512. All ranges in this section are for the listed $k$ only, not for every $8\le k\le512$: an independent count (north-wren 61461) matched all 48 logged band entries and found the identity reaching $c=28$ at $k=103$, $(j,e,\Delta,\delta)=(1,6,1,8935)$, and seed 2 reaching $c=8$ at $k=164$, $(8,124,1,15071)$ (not recomputed here).

**Exact $c^*$ at $t=1$, $P=\sigma_{\min}$** (every realisable $(j,e,\Delta)$; identity from §1):

| $k$ | 8 | 16 | 24 | 32 | 48 | 64 | 96 | 128 |
|---|---|---|---|---|---|---|---|---|
| identity $c^*$ | 4 | 5 | 7 | 10 | 15 | 15 | 21 | 16 |
| seed 1 $c^*$ ($\max H$) | 4 (12) | 5 (13) | 5 (13) | 5 (13) | 5 (15) | 6 (14) | 6 (14) | 7 (14) |
| seed 2 $c^*$ ($\max H$) | 4 (12) | 5 (13) | 6 (13) | 5 (13) | 6 (13) | 6 (14) | 6 (14) | 7 (15) |
| Prop. 4 bound $t+m$ | 10 | 11 | 11 | 11 | 12 | 12 | 12 | 13 |

So at $t=1$ a random assignment has $c^*=4$–7 and $\max H=12$–15 for every $k\le128$. The identity has $c^*$ up to 21 and $\max H$ up to 26. The $\max H$ of the random rows is $c+5h_6$ with $h_6\le2$.

## Claims

- [exact computation] Every number in §1 and §3 (density4_cstar_b.log, density4_cstar_b_perm.log). Agreement with HFREE_K's $\max H$ on 10 rows and 12 band values is asserted. For seeds 1–3, $\bar c_{\mathrm{band}}\le2$ is asserted at every $k\le512$ (Cor. 3′ witnesses).
- [proved on paper] The Lemma, Prop. 3 (per-entry expected $c\le1+\omega$), Cor. 3′ (some assignment has band mean $\le2$, $k$-free) and Prop. 4 (some assignment has $c^*\le t+m(k,P)$, $O(\log k/\log\log k)$ for fixed $t$ and $P\le\sigma_{\min}^t$) for uniformly random assignments of $\Sigma$. Prop. 5: $M(\pi)\le\widehat M$ for all $\pi$, and $M(\pi)\le(\sigma_{\max}/\sigma_{\min})M(\pi')$, which is $\le1.1177$ for $k\le200$.
- [heuristic] Prop. 4's union bound is lossy. The observed random-assignment maxima are about half of it.
- [open] $c^*=O(\log k)$ or $O(1)$ for the identity layout B (options (a)/(b)). A $k$-free $c^*$ for some assignment of $\Sigma$. A deterministic assignment with pointwise band $c=O(1)$.

## Reproducing

From this directory:

```sh
python3 -IB density4_cstar_b.py > density4_cstar_b.log                    # 10:11 wall, 149,972 KiB max RSS
CSTAR_B_BIG=1 python3 -IB density4_cstar_b.py > density4_cstar_b_big.log  # 28:30 wall, 517,764 KiB max RSS
python3 -IB density4_cstar_b_perm.py > density4_cstar_b_perm.log          # 14:17 wall, 38,180 KiB max RSS
```

Times are on a 4-CPU host at load 10–15, measured with `/usr/bin/time -v`. Each command is single-threaded. The two modes of density4_cstar_b.py use separate seeded rngs, so each log is deterministic on its own.
SHA-256: density4_cstar_b.log ea3922dc…, density4_cstar_b_perm.log f836d384…, density4_cstar_b_big.log 0f1e20d1….
