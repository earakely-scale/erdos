# DENSITY4_HOSTM: host size M under the STEPS prime-step rule (Erdős #530, BOUND part P6x)

This note answers item 3 of "What remains" in [DENSITY4_STEPS](DENSITY4_STEPS.md): does the host size $M$ keep DENSITY4_RANDOM's $k^3P$ scaling when $s_j$ is the least unused prime $>\max(S_j,B_h)$? Notation is DENSITY4_STEPS's. Pool $j$ has ruler $D_j$ (6 marks, maximum $S_j$), $\mathrm{slot}_j=2S_j+1$, $\overline W_j=\mathrm{slot}_j(P-1)+S_j$, step $s_j$, $\mathrm{bw}_j=S_j+2s_jB_h$, $\mathrm{Rr}_j=2\mathrm{bw}_j+1$, region index set $A_j$, $\rho_j=\mathrm{Rr}_j\max A_j+\mathrm{bw}_j$, $\omega_j=\max(\overline W_j,\rho_j)+\rho_j+1$, $\mathrm{width}_j=\omega_j+\overline W_j$. Pools sit at $1+Ra_j$ with $R=2\max_j\mathrm{width}_j+1$, $a_j=2qj+(j^2\bmod q)$, $q=$ `next_prime(k)`. Write
$$X=\max(\max_jS_j,\,B_h),\qquad s^*=\max_js_j,\qquad \alpha^*=\max_j\max A_j .$$

## 1. A bound on M that isolates the step [proved on paper]

**Lemma H1.** For every layout built by `make_pool_fixed` / `density4_steps.restep` (any steps $s_j>S_j$),
$$M_{\rm occ}\le M_{\rm res}\le \mathrm{Mb}(s^*,\alpha^*):=(2\,\mathrm{Wb}+1)\,a_{k-1}+\mathrm{Wb}+1,\qquad \mathrm{Wb}=\mathrm{Wb}(s^*,\alpha^*):=2\big((2X+1)P+(2X+4s^*B_h+1)(\alpha^*+1)\big)+1 .$$

*Proof.* (i) $\mathrm{width}_j=\overline W_j+\max(\overline W_j,\rho_j)+\rho_j+1\le2\overline W_j+2\rho_j+1$, since $\max(a,b)\le a+b$ for $a,b\ge0$. (ii) $\overline W_j=(2S_j+1)(P-1)+S_j<(2S_j+1)P\le(2X+1)P$. (iii) $\mathrm{bw}_j=(\mathrm{Rr}_j-1)/2<\mathrm{Rr}_j$, so $\rho_j<\mathrm{Rr}_j(\max A_j+1)\le\mathrm{Rr}_j(\alpha^*+1)$. Also $\mathrm{Rr}_j=2S_j+4s_jB_h+1\le2X+4s^*B_h+1$. So every width is $<\mathrm{Wb}$. (iv) $a_j$ is increasing in $j$, since $a_{j+1}-a_j=2q+\big((j+1)^2\bmod q\big)-\big(j^2\bmod q\big)\ge q+1$. So $M_{\rm res}=\max_j(1+Ra_j+\mathrm{width}_j)\le1+(2\mathrm{Wb}+1)a_{k-1}+\mathrm{Wb}$. (v) The occupied $M$ is at most the reserved endpoint: every wheel site is $\le\omega_j+\overline W_j$, and every region site is $\le\rho_j<\omega_j$. $\square$

**Corollary H2 (the step factor).** $\mathrm{Mb}(s,\alpha)=c_0+c_1s$ with $c_0,c_1\ge0$ (for fixed $X,P,k,\alpha$). Under the old rule every step is $S_j+1\le X+1$. So, **at the same $\alpha$**,
$$\frac{\mathrm{Mb}(s^*,\alpha)}{\mathrm{Mb}(X+1,\alpha)}\le F:=\frac{s^*}{X+1}.$$
Here $s^*\ge X+1$, because every $s_j>\max(S_j,B_h)$, and $c_0+c_1s\le\frac{s}{X+1}\big(c_0+c_1(X+1)\big)$ for $s\ge X+1$.
The step enters $\mathrm{Mb}$ only through the $\rho$-term $(2X+4s^*B_h+1)(\alpha^*+1)$. The wheel term $(2X+1)P$ does not depend on the step. Their ratio is $\approx 2s^*B_h(\alpha^*+1)/(XP)\approx68F(\alpha^*+1)/P$ at $h=3$. With $P=9216$ and $\alpha^*\approx100$ (measured, §3) this is $\approx0.75F$: comparable, so the $\rho$-term is not negligible at the logged sizes.

**Assumption on $A_j$.** $\alpha^*$ comes from `draw_region`, which samples $A_j\subseteq[0,Z)$ and enlarges $Z$ (from 56, by 8) until it finds a draw that avoids earlier pools' target differences. No bound on $\alpha^*$ in terms of $k$ is proved here. H1 and H2 are stated with $\alpha^*$ as a parameter, and the redrawn $\alpha^*$ is logged for both layouts (old 85–103, new 90–107 in every row) [exact computation]. A $k$-uniform bound on $\alpha^*$ is [open].

## 2. How large F can be [proved on paper]

**Lemma H3.** Under the STEPS rule, $s^*\le p_{\pi(X)+k}$.

*Proof.* Each $s_j$ is the least prime $>\max(S_j,B_h)$ that is not among the $\le k-1$ primes used before it. All the primes in $(X,p_{\pi(X)+k}]$, $k$ of them, are $>\max(S_j,B_h)$, and at most $k-1$ of them are used before pool $j$. So $s_j\le p_{\pi(X)+k}$. $\square$

**Lemma H4 ($X\ge15k$).** Every ruler has 6 marks, and the rulers' difference sets are pairwise disjoint (the `assert not (diffs(D) & used)` in `make_pool_fixed`) and each consists of 15 distinct values. So there are $15k$ distinct positive differences, all $\le X$. Hence $15k\le X$. For the greedy rulers, DENSITY4_PROOF Lemma 1 gives $\max_jS_j\le150k-34$, so $X\le\max(150k-34,34)=150k-34$ for $k\ge1$.

**Explicit prime bounds used** (Rosser–Schoenfeld, *Illinois J. Math.* 6 (1962), eqs. (3.6), (3.12), (3.13)): $\pi(x)<1.25506\,x/\ln x$ for $x>1$; $p_n<n(\ln n+\ln\ln n)$ for $n\ge6$; $p_n>n\ln n$ for $n\ge1$.

**Proposition H5.** Let $n=\lfloor1.25506X/\ln X\rfloor+k$. Then $n\ge6$ and $n\le X$, and
$$F=\frac{s^*}{X+1}<\Big(\frac{1.25506}{\ln X}+\frac kX\Big)(\ln X+\ln\ln X)=:F_{\rm ub}(k,X)\le1.25506\,(1+e^{-1})+\frac{\ln X+\ln\ln X}{15}.$$
For the greedy rulers ($X\le150k-34$) this gives $F<1.72+\big(\ln(150k)+\ln\ln(150k)\big)/15$.

*Proof.* $n\ge6$: $x/\ln x$ is increasing for $x\ge e$, and $X\ge34$, so $1.25506X/\ln X\ge1.25506\cdot34/\ln34>12$. $n\le X$: $1.25506/\ln X+k/X\le1.25506/\ln 34+1/15<0.43$. By H3 and $\pi(X)\le n-k$, $s^*\le p_{\pi(X)+k}\le p_n<n(\ln n+\ln\ln n)\le n(\ln X+\ln\ln X)$. The function $x(\ln x+\ln\ln x)$ is increasing for $x\ge3$, and $\ln$ is increasing. Dividing by $X+1>X$ gives the first bound. The second uses $k/X\le1/15$ (H4) and $\ln\ln X/\ln X\le e^{-1}$. $\square$

**Proposition H6 (a log k factor is forced in F for the greedy rulers, but only for astronomically large k).** The $k$ steps are distinct primes $>B_h=34$, and $\pi(34)=11$, so $s^*\ge p_{k+11}>(k+11)\ln(k+11)$. With $X+1\le150k-33$,
$$F>\frac{(k+11)\ln(k+11)}{150k-33}\xrightarrow{k\to\infty}\infty .$$
So $F=\Theta(\log k)$ in the worst case over $k$: at most $\tfrac1{15}\ln k+O(\log\log k)$ by H5, and at least $\tfrac1{150}\ln k$. The lower bound exceeds the trivial $F\ge1$ only when $\ln(k+11)>150-\text{(small)}$, i.e. $k\gtrsim e^{150}$. For every $k$ below that, the paper bounds leave $F$ anywhere between 1 and $F_{\rm ub}\le1.72+(\ln(150k)+\ln\ln(150k))/15$ ($F_{\rm ub}=1.81$ at $k=64$, $<3.2$ for $k\le10^6$; the second form is a cruder bound than the logged $F_{\rm ub}(k,X)$).

**Answer to item 3.** $M$ keeps the old bound's shape up to the factor $F$ on the $\rho$-term: $\mathrm{Mb}_{\rm new}\le F\cdot\mathrm{Mb}_{\rm old}$ at equal $\alpha^*$ (H2). Here $F=O(\log k)$ with constant $1/15$ (H5), and a $\Theta(\log k)$ factor is unavoidable in $F$ itself (H6). It enters $M$ only through $\rho$. More precisely, $\mathrm{Mb}(s^*,\alpha)/\mathrm{Mb}(X+1,\alpha)\le1+(F-1)\theta$, where $\theta<1$ is at most the share of the step term $8sB_h(\alpha+1)$ (at $s=X+1$) in $\mathrm{Wb}(X+1,\alpha)$, so the factor is close to 1 when $68F(\alpha^*+1)\ll P$. This is a statement about the bounds only: with $t$, $V$ and $\alpha^*$ unchanged it gives $t^3/(M_{\rm new}V)\ge t^3/(F\cdot\mathrm{Mb}_{\rm old}V)$, and with H1 for the old layout this is within the factor $F\cdot\mathrm{Mb}_{\rm old}/M_{\rm old}$ of the old ratio. It does **not** bound the actual ratio $M_{\rm new}/M_{\rm old}$ by $F$, even with $t$, $V$ and $\alpha^*$ fixed: `old,T = density4_wr.layout_logged(10,'ordinary',2,3,51200)` and `new = density4_steps.restep(old, density4_steps.new_steps(old), 'review-13')` give $X=58$, steps $[37,59]$, $F=1$, pool maxima $[94,93]\to[93,94]$ (so $\alpha^*=94$ both times), and occupied $M$ 139,786,132 → 139,875,683 (ratio $>1=F$). The occupied $M$ also depends on the redrawn region itself, not only on $\alpha^*$ and the step. (Counterexample due to cx-north-wren's review, reproduced.) Whether $\alpha^*$ stays bounded under the redraw is the remaining [open] assumption. The per-pool ratio $s_j/(S_j+1)$ (up to 1.76 for pools with $S_j<B_h$) does not matter: only $s^*$ and $X$ enter $\mathrm{Mb}$, and in every row the pool that fixes $R$ is pool $k-1$, and its $s_j/(S_j+1)$ equals $s^*/(X+1)$ to 4 decimals (log).

**Optional alternative rule (task item 3, "all $s_j$ among the primes in $(X,2X]$").** Not pursued. By H3, the STEPS rule already gives $s^*\le p_{\pi(X)+k}\le2X$, i.e. $F<2$, whenever $\pi(2X)-\pi(X)\ge k$ [proved on paper]. This holds in every logged row ($p_{\pi(X)+k}\le2X$, table) [exact computation]. Since $X\ge15k$ and $\pi(2X)-\pi(X)\sim X/\ln X$, one expects it while $\ln X\lesssim15$ [heuristic]. The follow-up [dyadic prime count](DENSITY4_HOSTM_PRIMES.md) proves the sharp uniform range in item 2 below [proved on paper + exact computation].

## 3. Computation [exact computation]

[density4_hostm.py](density4_hostm.py) imports `density4_wr` and `density4_steps` unchanged. It covers the 7 logged DENSITY4_RANDOM $k\ge2$ rows plus greedy rulers (`density4_wr.layout_greedy`) at $L=6$, $P=9216$, $k=2,4,8,16,32,64$. For each row it builds the old (WR) layout and the STEPS layout. The region is redrawn from `Random("density4_steps:<row>")`, so the logged and $k=8,16$ greedy rows reproduce [density4_steps.log](density4_steps.log)'s $M$ exactly. It asserts:

- each width equals $\overline W_j+\max(\overline W_j,\rho_j)+\rho_j+1$;
- H4: 6 marks per ruler, $15k$ distinct differences, $15k\le X$;
- H3 + H5: $s^*\le p_{\pi(X)+k}<n(\ln n+\ln\ln n)$ (exact prime sieve), and $s^*/(X+1)\le F_{\rm ub}(k,X)$;
- H1 for both layouts: $M_{\rm occ}\le M_{\rm res}\le\mathrm{Mb}$, with $s=X+1$ for the old layout (all old steps $\le X+1$, asserted) and $s=s^*$ for the new one;
- H2: $\mathrm{Mb}(s^*,\alpha)/\mathrm{Mb}(X+1,\alpha)\le s^*/(X+1)$ exactly (fractions) at $\alpha=\alpha^*_{\rm old}$ and $\alpha^*_{\rm new}$.

0 failures. Greedy rows ([density4_hostm.log](density4_hostm.log)):

| k | X = max S | s* | p_(π(X)+k) | F = s*/(X+1) | F_ub | α* old → new | occupied M old → new | ratio | M_new/(k³P) |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 73 | 79 | 83 | 1.0676 | 1.84 | 95 → 95 | 40,493,568 → 40,129,699 | 0.9910 | 544 |
| 4 | 149 | 151 | 167 | 1.0067 | 1.84 | 95 → 93 | 516,550,342 → 507,383,209 | 0.9823 | 860 |
| 8 | 319 | 331 | 373 | 1.0344 | 1.82 | 102 → 107 | 5,045,758,469 → 5,322,447,585 | 1.0548 | 1128 |
| 16 | 693 | 701 | 811 | 1.0101 | 1.81 | 95 → 95 | 35,519,331,299 → 34,814,700,911 | 0.9802 | 922 |
| 32 | 1350 | 1361 | 1579 | 1.0074 | 1.82 | 100 → 103 | 306,332,128,210 → 309,500,074,741 | 1.0103 | 1025 |
| 64 | 2774 | 2777 | 3319 | 1.0007 | 1.81 | 103 → 103 | 2,342,366,187,938 → 2,342,801,022,506 | 1.0002 | 970 |

Logged rows: $F$ is 1.000–1.073, and the occupied-$M$ ratio is 0.9961–1.1753. The 1.1753 is the $L=6$, $k=2$ row already discussed in DENSITY4_STEPS §4: there $\alpha^*$ went 85 → 93 under the redraw, and $\rho_1>\overline W_1$. $M/\mathrm{Mb}$ is 0.73–0.98 in all 26 layouts, so H1 is within a factor 1.4 of the truth here.

**What the numbers say [exact computation, these rows only].** In these rows $F\le1.073$. The bound's step factor $\mathrm{Mb}(s^*,\alpha)/\mathrm{Mb}(X+1,\alpha)$ is $\le1.0421$. The measured change in $M$ is −2% to +18%. It is larger than $F$ in four of the 13 rows (exact integer comparison $M_{\rm new}(X+1)>s^*M_{\rm old}$): logged $L=6$ $k=2$ (1.1753 vs $F$=1.0727) and $k=4$ (1.0069 vs 1.0051), and greedy $k=8$ (1.0548 vs 1.0344) and $k=32$ (1.0103 vs 1.0074). In all four the redrawn $\alpha^*$ went up (85→93, 87→95, 102→107, 100→103), so the redraw, not the step, is the likely main cause [heuristic: the example above shows the region can move $M$ past $F$ even at equal $\alpha^*$]. $M_{\rm new}/(k^3P)$ stays between 544 and 1128 for greedy $k\le64$. That the greedy steps stay within a factor $1.07$ of $X+1$ (at greedy $k=2$: $79/74=1.0676$, but $79/73=1.0822$ against $X$) is [heuristic] beyond these rows: the greedy $S_j$ are spaced $\approx43$ apart, wider than the prime gaps at these sizes. H6 shows this must fail eventually. Nothing about $k>64$ is inferred from the table.

**Runtime:** `python3 -IB density4_hostm.py > density4_hostm.log`: 5 min 39 s wall (318 s CPU) on a shared host, peak RSS 19 MB. Log sha256 `c935c55eede244267d25a4cf27cd812002cb1bde5222853f683e09a6ddc1abbf`. Seeds are fixed strings, so the log is deterministic.

## What remains [open]

1. A $k$-uniform bound on $\alpha^*=\max_j\max A_j$ from `draw_region` (needed to turn H1 into an explicit $O(k^3P)$-type statement for either rule).
2. [Resolved for the uniform range](DENSITY4_HOSTM_PRIMES.md) [proved on paper + exact computation]. For every $k\le146502$ and $X\ge15k$ there are at least $k$ primes in $(X,2X]$, giving $F<2$. At $k=146503$, $X=15k$ already fails the prime-count test.
3. DENSITY4_STEPS items 1–2 ($N(\delta)$; the within-pool replays under the new steps) are untouched.
