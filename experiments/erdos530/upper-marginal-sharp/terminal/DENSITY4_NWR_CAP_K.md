# DENSITY4_NWR_CAP_K: N(δ) as k grows — growth in the translated layout, and a layout with N ≤ 1 (Erdős #530, BOUND part P6ν)

This note answers the **[open]** item of [DENSITY4_NWR_CAP](DENSITY4_NWR_CAP.md): is $\max_\delta N(\delta)$ bounded independently of $k$? Notation is [DENSITY4_WR](DENSITY4_WR.md)'s and [DENSITY4_NWR](DENSITY4_NWR.md)'s. $N(\delta)$ for pool $j$ and a realizable wheel difference $\delta$ of pool $j$ is the number of pools $j'\ne j$ with a region pair at difference $\delta$ that is not s-family. The NWR_CAP translation moves only wheel sites, so $N$ is the same in the WR layout and in the translated one. The script asserts that the region sites, rulers and slots agree.

**Answer.**

1. In the translated greedy layout, $\max N$ is **4 at $k=64$** (it was 1, 2, 2, 3, 2 at $k=2..32$) [exact computation]. $k=128$ is not reported, and no run can produce it: with this seed, WR's greedy baseline `density4_wr.layout_greedy(6, "ordinary", 128, 3, 9216)` cannot be completed (§2, "k = 128"). The new maxima come from a mechanism that has no $k$-free bound: one $\beta\in B+B$ and many long pools whose steps $s_{j'}$ fall in $(\delta/(\beta+1),\delta/\beta)$ (§2). We prove no growth rate; the heuristic count in §2 predicts slow unbounded growth [heuristic].
2. The **DISJ rule** (§3) changes only the helper steps (still distinct primes, as in [DENSITY4_STEPS](DENSITY4_STEPS.md)) and the region draw. It makes the non-s-family difference sets of different pools pairwise disjoint, so $N(\delta)\le1$ for every $\delta$ and every $k$ [proved on paper]. Its cost is $M_{\rm DISJ}/M_{\rm WR}$ between 1.22 and 1.47 for $k=2..64$ [exact computation], with no visible trend in $k$. We don't prove a $k$-free bound on that cost.

## 1. Where non-s-family pairs come from [proved on paper]

By WR Lemma B1 (which holds for every helper step $s>\max(S,B_h)$, DENSITY4_STEPS §2), a non-s-family pair of pool $j'$ at difference $\delta$ is one of these:

- **within-record**: the same record $e$, opposite sides, $\delta=\ell_e+s_{j'}\beta$ with $\beta=b+b'\in B+B=\{0,11,22,24,34,35,45,48,58,68\}$ at $h=3$;
- **cross-record**: records $e\ne e_2$, $\delta=\mathrm{Rr}_{j'}a+f$ with $a=A_{e_2}-A_e>0$ and $|f|\le\mathrm{bw}_{j'}$.

**Lemma 1.** For every $\delta$, at most one pool has a within-record pair with $\beta=0$ at $\delta$.
*Proof.* Such a pair has $\delta=\ell_e\in\mathrm{diff}(D_{j'})$, and the greedy rulers have pairwise disjoint difference sets (`density4_rulers.greedy`; the script also asserts it). $\square$

**Lemma 2.** If pool $j'$ has a within-record pair with $\beta\ge1$ at $\delta$, then $s_{j'}\beta<\delta<s_{j'}(\beta+1)$.
*Proof.* $1\le\ell_e\le S_{j'}<s_{j'}$. $\square$

So
$$N(\delta)\ \le\ 1+\sum_{\beta\in(B+B)_{>0}}\#\{j':\ \delta/(\beta+1)<s_{j'}<\delta/\beta,\ \delta-s_{j'}\beta\in L_{j'}\}\ +\ \#\{j':\ \delta\text{ is a cross-record difference of }j'\},$$
where $L_{j'}$ is pool $j'$'s set of ten record lengths. Record-mark differences ($b=b'=0$, both kinds) are distinct across pools, because `draw_region` rejects overlaps with earlier pools (`tused`); the script asserts this too. The other $\beta$ and the other cross-record offsets are not controlled by WR's layout.

## 2. The translated greedy layout up to k = 64 [exact computation]

Layout: `density4_nwr_cap.translate(density4_wr.layout_greedy(6, "ordinary", k, 3, 9216))`, both imported unchanged. For every pool and every realizable $\delta$ (`density4_nwr.realizable`, 285,680 per pool) the script computes $N(\delta)$ from `density4_nwr.nons_counter`. It also classifies every pair as above and asserts that the classification reproduces NWR's direct count. A second pass re-asserts the reported maximum on every realizable $\delta$.

| $k$ | (pool, realizable δ) pairs | max $N$ | argmax (pool, δ) | pools at the argmax (class) | histogram of $N$ (1, 2, 3, 4, …) |
|---:|---:|---:|---|---|---|
| 2 | 571,360 | 1 | (0, 34) | 1: within β=0 | 1196 |
| 4 | 1,142,720 | 2 | (0, 1683) | 1: within β=22; 3: within β=11 | 4751, 10 |
| 8 | 2,285,440 | 2 | (0, 1683) | 1: within β=22; 3: within β=11 | 12829, 52 |
| 16 | 4,570,880 | 3 | (8, 63013) | 0, 1, 13: cross (a = 22, 6, 1) | 28450, 148, 1 |
| 32 | 9,141,760 | 2 | (0, 1683) | 1: within β=22; 3: within β=11 | 61544, 493 |
| 64 | 18,283,520 | **4** | (10, 25825) | 0: cross (a=9); 50, 52, 53: within β=11 | 129207, 1212, 15, 1 |

Rows $k\le32$ agree with DENSITY4_NWR's table (max $N$ = 1, 2, 2, 3, 2, at the same pools and $\delta$). The histogram column counts (pool, realizable δ) pairs with $N=1,2,\dots$. Within-record pools with $\beta=11$ give 2 pairs each ($b+b'=0+11$ in both orders). At $k=16$ the maximum comes from three cross-record pools, so both classes contribute.

**The k = 64 witness.** Pool 10 ($S=476$) has the realizable difference $\delta=25825$. Three long pools contribute within-record pairs with $\beta=11$: pools 50, 52 and 53, with steps $s=2188, 2265, 2306$, all in $(25825/12,\,25825/11)=(2152.1,\,2347.7)$. Their lengths are $25825-11s=1757,\ 910,\ 459$. Pool 0 adds a cross-record pair ($a=9$, $f=-248$). Each long pool gives 2 pairs ($b+b'=11$ in two orders).

**Mechanism [heuristic].** Fix $\beta\ge11$. The greedy maxima grow about linearly, $S_j\approx cj$ with $c\approx43$ near $j=50$. So the interval $(\delta/(\beta+1),\delta/\beta)$ contains about $\delta/(c\beta(\beta+1))$ steps. Each one hits if one of its ten lengths equals $\delta-s\beta$, which happens with "probability" about $10/S\approx10\beta/\delta$. So each $\delta$ sees a roughly Poisson number of within-record pools with mean $\lambda\approx(10/c)\sum_{\beta>0}1/(\beta+1)\approx0.07$, independent of $\delta$ and $k$. The number of $\delta$ in range grows with $k$, since $\delta$ goes up to about $69S_{k-1}$. A maximum of $n$ such counts grows like $\log n/\log\log n$. On this heuristic, no $k$-free bound holds for the greedy layout, but growth is very slow, in line with the table. **This is not a proof.**

**k = 128.** With this seed, WR's greedy baseline cannot be completed at $k=128$, so no run time is enough. Pool 0's right marks for records 8 and 9 are 249869 and 252761, which puts their difference 2892 in `tused`. Pool 66's ruler $[0,572,1150,1729,2310,2892]$ has 2892 as a record length (edge 5), so every region drawn at pool 66 is rejected. cx-north-wren found this (task thread, 60695/60716) by replaying the unmodified WR constructors through pool 66 with a guard on `lengths ∩ tused`. I have not re-run it [reported by a reviewer]. The earlier "did not finish within 25 minutes" was this, not slowness.

## 3. The DISJ rule: N(δ) ≤ 1 for every k [proved on paper]

Take WR's greedy rulers and positions. Let $U$ start as the union of every pool's ten record lengths. Then for $j=0,1,\dots,k-1$:

1. **Step.** $s_j$ is the least prime $>\max(S_j,B_h)$, unused by earlier pools, such that the within-record differences $\{\ell_e+s_j\beta:\beta\in(B+B)_{>0}\}$ avoid $U$.
2. **Region.** Draw $A_j$ with `draw_region`'s schedule (10-subsets of $[0,Z)$, Sidon with doubles, $Z=56,64,\dots$, 20,000 tries per $Z$). Accept the first $A_j$ whose cross-record differences avoid $U$ and the pool's own within-record differences.
3. Add pool $j$'s within- and cross-record differences to $U$.

Everything else is [DENSITY4_STEPS](DENSITY4_STEPS.md)'s `restep` (WR's $\omega$ rule, the region sites from $A_j$), followed by NWR_CAP's translation. The script runs `restep` itself with this step stream and draw. It patches `density4_steps.draw_region` and copies none of the code.

**Theorem.** Under DISJ, the non-s-family difference sets of distinct pools are disjoint. Hence $N(\delta)\le1$ for every $\delta$ (realizable or not), every pool and every $k$.
*Proof.* Lengths of distinct pools are disjoint (Lemma 1's proof). Every other non-s-family difference of pool $j$ is a within-record difference with $\beta>0$ (step 1) or a cross-record difference (step 2). Both avoid $U$, which holds every length of every pool and every non-s-family difference of pools $<j$. So no difference of pool $j$ equals one of an earlier pool. $N(\delta)$ counts pools $j'\ne j$ having $\delta$ in their set, so it is at most 1. $\square$

**Existence, and what the implementation does [proved on paper].** Given a completed WR baseline (rulers, positions, lengths), steps 1–2 can always be carried out: $U$ is finite at each stage. For step 1, every within-record difference with $\beta>0$ exceeds $11s_j$, so any prime $s_j>\max U/11$ works, and there are infinitely many primes. For step 2, let $m$ exceed $\max U$ and the pool's own within-record differences, and let $G$ satisfy $\mathrm{Rr}_j G-\mathrm{bw}_j>m$. Every cross-record difference of a region $A$ is $\mathrm{Rr}_j(a-a')+(\text{offset difference})$ with $a\ne a'\in A$ and offsets differing by at most $\mathrm{bw}_j$, so it exceeds $m$ as soon as all gaps of $A$ are $\ge G$. For example, $A=\{G\cdot2^i:0\le i\le9\}$ is Sidon with doubles (sums of two powers of 2 are distinct) and has all gaps $\ge G$. So a valid $A_j$ exists.

The script *samples* $A_j$ (20,000 uniform tries per $Z$, then $Z\mathrel{+}=8$). It still ends with probability 1. For a uniform 10-subset of $[0,Z)$, the chance of a gap $<G$ is at most $\binom{10}{2}\cdot2G/Z$, and the chance of a coincidence $a+b=c+d$ (other than the trivial ones) is $O(1/Z)$ (there are $O(Z^3)$ such quadruples and $O(Z^2)$ triples $2a=c+d$, each inside the subset with probability $O(Z^{-4})$, resp. $O(Z^{-3})$). So each try succeeds with probability $1-O((G+1)/Z)\to1$, and the draw stops at some finite $Z$ almost surely. This is termination with probability 1, not a deterministic bound on the number of tries. A deterministic fallback (try $\{G\cdot2^i\}$ after the 20,000 random tries) would make it unconditional, but it is not implemented. Every run reported here ended.

**The WR baseline is a hypothesis.** `disj_layout` first builds the full WR greedy baseline and only then re-steps it. At $k=128$ that baseline does not exist with this seed (§2, "k = 128"), so `disj_layout(128)` cannot finish either. The existence argument above is about DISJ given any completed WR input. It does not show that WR's own sampler completes for every $k$, and the code is scoped to $k$ where it does ($k\le64$ here).

**What is kept.** WR's B1 holds because $s_j>\max(S_j,B_h)$ (DENSITY4_STEPS §2). The steps are distinct primes $>B_h$, so STEPS' "at most one s-family per $\delta$" carries over. NWR_CAP's translation gives zero wheel–region overlap, by the same proof, since it uses only $\rho_j$. Record-mark differences are a subset of the non-s-family differences, so `draw_region`'s `tused` condition holds too. The script asserts the B1 prerequisites (inside `restep`), distinct prime steps, the translation's inequalities (inside `translate`), pairwise disjointness of the non-s-family sets, and $N\le1$ on every realizable $\delta$ of every pool.

**Cost [exact computation].** $M$ is the occupied size from STEPS' `host_M`, and all three layouts are translated. The ratio uses $t=33k$ and $V=216$, as in NWR_CAP.

| $k$ | $M$/$M_{\rm WR}$, STEPS | $M$/$M_{\rm WR}$, DISJ | $t/(MV)^{1/3}$ WR | STEPS | DISJ | max $N$, DISJ |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1.005807 | 1.239976 | 0.032032980 | 0.031971216 | 0.029816704 | 1 |
| 4 | 0.987819 | 1.243800 | 0.027419012 | 0.027531251 | 0.025495777 | 1 |
| 8 | 0.985563 | 1.462062 | 0.025653336 | 0.025777990 | 0.022602434 | 1 |
| 16 | 1.005381 | 1.225719 | 0.026770783 | 0.026722939 | 0.025014821 | 1 |
| 32 | 1.032580 | 1.315851 | 0.026108494 | 0.025830966 | 0.023825729 | 1 |
| 64 | 0.994061 | 1.291975 | 0.026504792 | 0.026557474 | 0.024335466 | 1 |

Rows $k\le32$ come from [density4_nwr_cap_k.log](density4_nwr_cap_k.log), and $k=64$ from [density4_nwr_cap_k_disj64.log](density4_nwr_cap_k_disj64.log).

The $Z$ that DISJ reaches stays between 88 and 216 at every $k$ (per-pool lists are in the log). It doesn't grow with $k$, because the density of $U$ near pool $j$'s cross-record range $[\mathrm{bw}_j,\rho_j]$ is about (number of earlier differences)/$\rho_j$, and $\rho_j$ grows with $S_j$ too [heuristic]. A paper bound on $Z$ and on the steps, and so a proved $k$-free cost, is **[open]**.

## 4. What this does and doesn't settle

- [proved on paper] Under DISJ, $N(\delta)\le1$ for all $k$. In WR Lemma B2's region–region bound, the $2(h+1)N(\delta)$ term drops to at most $2(h+1)=8$. Together with STEPS' s-family part of 20, this gives a $k$-free region–region load of at most 28 at $h=3$, below $T=36$.
- [exact computation] Its cost in $M$ is a factor of 1.22–1.47 for $k\le64$, which is $0.88$–$0.94$ of the ratio $t/(MV)^{1/3}$.
- [exact computation + heuristic] In the greedy WR/NWR_CAP layout, $N$ reaches 4 at $k=64$, by the mechanism of §2.
- [open] A paper bound on DISJ's cost uniform in $k$, and the other P6 load and replay conditions (NWR_CAP's open list).

## Reproduction

In this directory:

- `python3 -IB density4_nwr_cap_k.py > density4_nwr_cap_k.log`: Part 1 for $k=2,\dots,64$ and Part 2 for $k=2,\dots,32$. 8 min 47 s wall time, peak RSS 134,404 KiB.
- `python3 -IB density4_nwr_cap_k.py disj 64 > density4_nwr_cap_k_disj64.log`: Part 2 at $k=64$. 7 min 10 s wall time, peak RSS 64,912 KiB.

Times are from `/usr/bin/time -v` on a shared 4-core host at load ≈ 13, with the two runs in parallel. Seeds are fixed strings. Earlier separate runs of Part 1 at $k\le64$ and Part 2 at $k=64$ gave the same lines. Log sha256: `962ef79f…` (main), `80e2eed4…` (disj64). Run a single part with `measure [k ...]` or `disj [k ...]`. Per-$k$ times go to stderr. [Checker](density4_nwr_cap_k.py) · [Log](density4_nwr_cap_k.log)
