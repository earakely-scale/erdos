# DENSITY4_WR: wheel–region and region–region cross loads (Erdős #530, BOUND part P6k)

This note handles item 2 of "What is missing" in [DENSITY4_PROOF](DENSITY4_PROOF.md). It fixes the dependence of $\omega$ on the drawn positions, proves the expectation and a tail bound for $\mathrm{wr}_{j'}(\delta)$, and gives an exact formula for $\mathrm{rr}_{j'}(\delta)$ with a $k$-free per-pool bound. It does **not** close P6 and claims no value of $P$. What stays open is listed at the end.

Notation is DENSITY4_PROOF's and `make_pool`'s. Pool $j$ has ruler $D_j$ with maximum $S_j$, slot $\sigma_j=2S_j+1$, helper step $s_j=S_j+1$, $h$ helpers per record, $n_R=20(h+1)$ region sites in $[0,\rho_j]$, and $w$ positions $\mathrm{pos}_j\subseteq\{0,\dots,P-1\}$. $\overline W_j=\sigma_j(P-1)+S_j$ is the largest possible wheel offset. Out of scope, as the task says: the ww term (P6i, P6l) and the $\Delta=0$ event (P6j).

## 1. The layout change [proved on paper]

**Change.** Replace `omega = max(W, rho) + rho + 1` (with $W=\sigma_j\max\mathrm{pos}_j+S_j$) by
$$\omega_j=\max(\overline W_j,\rho_j)+\rho_j+1,\qquad\overline W_j=\sigma_j(P-1)+S_j .$$
$\omega_j$ is not drawn, so the seeded stream and therefore $D_j$, $\mathrm{pos}_j$, $A_j$ are unchanged. [density4_wr.py](density4_wr.py) rebuilds the logged DENSITY4_RANDOM rows this way and asserts that the rulers equal the logged ones.

**What it changes.**

- *Span.* Wheel sites lie in $[\omega_j,\omega_j+\overline W_j]$, so the pool width is at most $2\max(\overline W_j,\rho_j)+\rho_j+1+S_j=O(\sigma_jP+\rho_j)$, as before. Against the old layout, $\omega$ and the width grow by at most $2(\overline W_j-W)=2\sigma_j(P-1-\max\mathrm{pos}_j)$. For a uniform $w$-subset $\mathbb E(P-1-\max\mathrm{pos})=(P-w)/(w+1)$, so the expected relative growth is $O(1/w)$. The shift $R=2\max\text{width}+1$ is recomputed from the widths. DENSITY3 Lemma 1 needs only $R>2\,\text{width}$, so it still holds.
- *Separation (Lemma 4).* Region sites lie in $[0,\rho_j]$ and wheel sites in $[\omega_j,\omega_j+\overline W_j]$. A wheel–region difference is therefore at least $\omega_j-\rho_j\ge\max(\overline W_j,\rho_j)+1$. That exceeds every wheel–wheel difference ($\le\overline W_j$) and every region–region difference ($\le\rho_j$), exactly as before. The script asserts this for every pool.
- *Within-pool four-sets are unchanged up to translation.* Let $a+b=c+d$ be a within-pool four-set with $n_L$ wheel sites on the left and $n_R'$ on the right, and say $n_L>n_R'$. Then $(n_L-n_R')\,\omega_j\le n_R'\overline W_j+(2-n_R')\rho_j$, which is less than $\omega_j$ when $n_R'\le1$. So $n_L=n_R'$. A balanced four-set does not involve $\omega_j$. The old $\omega$ also satisfied $\omega\ge W+\rho+1$, so the same holds there. Hence a pool's within-pool four-set hypergraph under the new layout is the old one with the wheel block translated, and site order is preserved. For $k=1$ every initial load and every replay of DENSITY4_RANDOM is therefore unchanged. For $k\ge2$, ww and rr differences are unchanged, and only wr differences move by $\omega^{\rm new}-\omega^{\rm old}$. **[open]** Whether every logged $k\ge2$ row still passes its load test and replay at the same $(h,P)$ was not rerun.
- Lemma 3 (ww), Lemma 5, DENSITY4_TAIL and DENSITY4_GAP0 use only differences inside the wheel block, so they are unaffected.

## 2. The wheel–region term [proved on paper]

Fix a wheel pair of pool $j$ with difference $\delta$ and a pool $j'\neq j$. Drop the primes when only $j'$ is involved: $\omega,\sigma,D,\mathrm{Reg},\mathrm{pos}$ are pool $j'$'s.

**Lemma A1 (exact).**
$$\mathrm{wr}_{j'}(\delta)=\sum_{p\in\mathrm{pos}}c(\delta,p),\qquad c(\delta,p)=\#\{d\in D:\ \omega+\sigma p+d-\delta\in\mathrm{Reg}\}\in\{0,\dots,6\}.$$
Also define $C(\delta)=\sum_{p=0}^{P-1}c(\delta,p)$. Then $C(\delta)\le6n_R$.

*Proof.* In a wheel–region pair the wheel site is the larger one (separation), so a pair at difference $\delta$ is a triple $(p,d,r)$ with $\omega+\sigma p+d-r=\delta$. For fixed $(p,d)$, $r$ is determined, which gives $c\le6$. For fixed $(r,d)$, $p$ is determined, which gives $C\le6n_R$. $\square$

**Model.** $\mathrm{pos}_{j'}$ is a uniform $w$-subset of $\{0..P-1\}$, independent of $D_{j'}$, of $\mathrm{Reg}_{j'}$, and of everything in pool $j$, including $\delta$. This is Lemma 5's modelling assumption: the script draws everything from one seeded stream. Under the new layout $\omega_{j'}$ is a function of $D_{j'},\rho_{j'},P$ only, so $c(\delta,\cdot)$ is fixed once $\delta$ and pool $j'$'s non-position data are fixed. That independence is what the old layout lacked.

**Lemma A2 (expectation).** $\mathbb E\,\mathrm{wr}_{j'}(\delta)=\frac wP\,C(\delta)\le\frac{6n_Rw}{P}$ for every $\delta$.

*Proof.* By A1 and $\Pr[p\in\mathrm{pos}]=w/P$, using linearity, conditional on $\delta$ and pool $j'$'s non-position data. $\square$

**Lemma A3 (tail).** With $\mu=\mathbb E\,\mathrm{wr}_{j'}(\delta)$ and every real $t\ge\mu$,
$$\Pr[\mathrm{wr}_{j'}(\delta)\ge t]\le e^{-\mu/6}\Bigl(\frac{e\mu}{t}\Bigr)^{t/6}\le\Bigl(\frac{6e\,n_Rw}{Pt}\Bigr)^{t/6}.$$

*Proof.* The indicators $X_p=[p\in\mathrm{pos}]$ are negatively associated (Joag-Dev–Proschan 1983, Thm 2.11, as in DENSITY4_TAIL Lemma 2). Each $e^{\lambda c_pX_p}$ is a nondecreasing function of one variable, so $\mathbb E e^{\lambda\,\mathrm{wr}}\le\prod_p\mathbb E e^{\lambda c_pX_p}$. For $c\in[0,6]$, convexity gives $e^{\lambda c}-1\le\frac c6(e^{6\lambda}-1)$. So $\mathbb E e^{\lambda c_pX_p}=1+\frac wP(e^{\lambda c_p}-1)\le\exp\bigl(\frac wP\frac{c_p}6(e^{6\lambda}-1)\bigr)$, and the product is at most $\exp\bigl(\frac\mu6(e^{6\lambda}-1)\bigr)$. Apply Markov's inequality with $6\lambda=\ln(t/\mu)$. The second inequality holds because $-\mu/6+\frac t6\ln\mu$ is nondecreasing for $\mu\le t$. $\square$

So $\mathrm{wr}$ is Chernoff-dominated by 6 times a Poisson($\mu/6$) variable. This is simpler than DENSITY4_TAIL's $N(\Delta)$: no splitting into disjoint pair families is needed.

**Lemma A4 (which pools reach a wheel pair).** If $\mathrm{wr}_{j'}(\delta)>0$ for a wheel-pair difference $\delta$ of pool $j$, then $S_{j'}<S_j$ and $\rho_{j'}<\overline W_j$.

*Proof.* $\delta\le\overline W_j$, and $\delta\ge\omega_{j'}-\rho_{j'}\ge\max(\overline W_{j'},\rho_{j'})+1$. So $\overline W_{j'}<\overline W_j$, i.e. $S_{j'}<S_j$. $\square$

In particular the wheel pairs of the pool with the shortest ruler receive no wr load at all, and the pool with the longest ruler contributes wr to no other pool's wheel pairs. (The load is one-directional: in the logged L=6, k=2 row, pool 1 (S=54) has the wheel pair (1274531, 1617336) at $\delta=342805$, matched by pool 0's (S=28) region–wheel pair (341392, 684197).) Summing A2 over pools,
$$\mathbb E\sum_{j'\ne j}\mathrm{wr}_{j'}(\delta)\le\frac{6n_Rw}P\cdot\#\{j':S_{j'}<S_j\}.$$
**This worst case is not $k$-free.** The pool of the $i$-th shortest ruler gets a factor $i-1$. **On average over $\delta$ it is $k$-free.** Each triple $(r,d,p)$ produces exactly one $\delta$, so $\sum_\delta C_{j'}(\delta)=6n_RP$. If pool $j$ has the $i$-th shortest ruler, then $S_j\ge15i$ (DENSITY4_PROOF Part 1: it only uses disjointness of the difference sets), so $\overline W_j\ge(30i+1)(P-1)$. Then
$$\frac1{\overline W_j}\sum_{\delta=1}^{\overline W_j}\ \sum_{j'\ne j}C_{j'}(\delta)\le\frac{(i-1)\,6n_RP}{(30i+1)(P-1)}<\frac{n_R}{5}\cdot\frac P{P-1}.$$
This is an average over all $\delta\in[1,\overline W_j]$. Wheel-pair differences are not uniform on that range, so carrying it over to the wheel pairs that actually occur is [heuristic].

## 3. The region–region term

A pool's region (from `make_pool`) has 10 records $e$ with distinct lengths $\ell_e\in\mathrm{diff}(D)\subseteq[1,S]$. Record $e$ is the set $\mathrm{Rr}\,A_e+c+\tau_e$ with
$$\tau_e=\{-sB_i:0\le i\le h\}\cup\{\ell_e+sB_i:0\le i\le h\},$$
where $s=S+1$, $c=sB_h$, $B_i=2qi+(i^2\bmod q)$ ($q$ the least prime $\ge h+1$, as `next_prime(h+1)`; Sidon with doubles, asserted), $A$ is Sidon with doubles (asserted by `draw_region`), $\mathrm{bw}=S+2sB_h$ and $\mathrm{Rr}=2\mathrm{bw}+1$. The `tused` set makes the 190 *mark* differences of different pools pairwise disjoint. That fact is not needed below.

**Lemma B1 (exact rr, one pool) [proved on paper].** For $\delta\ge1$ write $\delta=\mathrm{Rr}\,a+f$ with $|f|\le\mathrm{bw}$; this is unique.

- $a=0$ (same record): $\mathrm{rr}(\delta)=20$ if $s\mid\delta$ and $\delta/s\in B-B$. It is $\#\{(i,i'):B_i+B_{i'}=\beta\}\in\{1,2\}$ if $\delta\equiv\ell_e\pmod s$ for the (unique) such $e$ and $\beta=(\delta-\ell_e)/s\in B+B$. Otherwise it is $0$.
- $a\ge1$ (two records): $\mathrm{rr}(\delta)=\#\{x\in\tau_e:x+f\in\tau_{e'}\}\le2(h+1)$ for the unique $(e,e')$ with $A_{e'}-A_e=a$, and $0$ if there is none.

Hence $\mathrm{rr}_{j'}(\delta)\le\max(20,2(h+1))$ for every $\delta$, **independent of $k$** ($=20$ for $h\le9$).

*Proof.* Offsets $\tau_e$ lie in $[-c,\mathrm{bw}-c]$, so a same-record difference is at most $\mathrm{bw}$, while a two-record difference is $\mathrm{Rr}(A_{e'}-A_e)+(y-x)$ with $|y-x|\le\mathrm{bw}$. Uniqueness of $(a,f)$ follows from $\mathrm{Rr}=2\mathrm{bw}+1$. Inside $\tau_e$, left–left and right–right differences are $\pm s(B_i-B_{i'})$, which are $\equiv0\pmod s$. Left–right differences are $\ell_e+s(B_i+B_{i'})$, which are $\equiv\ell_e\not\equiv0$. Every right site exceeds every left site. Since $B$ is Sidon, a positive $b\in B-B$ has exactly one representation. That gives one left–left and one right–right pair per record, 20 in all. The $\ell_e$ are distinct elements of $[1,S]$, so they are distinct mod $s$, which fixes $e$. Then $\beta$ is fixed, and Sidon-with-doubles fixes $\{i,i'\}$, with 2 ordered pairs if $i\ne i'$. For $a\ge1$, $A$ Sidon fixes $(e,e')$, and each $x$ has at most one partner. $\square$

**Lemma B2 (summed over pools) [proved on paper].**
$$\sum_{j'\ne j}\mathrm{rr}_{j'}(\delta)\le10h(h+1)+2(h+1)\,N(\delta),$$
where $N(\delta)$ is the number of pools $j'$ with a region pair at difference $\delta$ that is not left–left/right–right ("s-family"). $N(\delta)\le\#\{j':\rho_{j'}\ge\delta\}\le k-1$, and no better bound is proved.

*Proof.* A pool contributes s-family pairs only if $\delta=s_{j'}b$ with $b\in(B-B)_{>0}$, and then exactly 20. The steps $s_{j'}=S_{j'}+1$ are pairwise distinct, because $S_{j'}\in\mathrm{diff}(D_{j'})$ and the difference sets are disjoint. So $j'\mapsto\delta/s_{j'}$ is injective into a set of size $h(h+1)/2$. Every other contribution is at most $\max(2,2(h+1))$ by B1. $\square$

So the s-family part is $k$-free but not small: $10h(h+1)=120$ at $h=3$, which exceeds $T=36$ at $L=6$. It is attained only if $\delta$ is simultaneously $s_{j'}b_{j'}$ for $h(h+1)/2$ pools. The non-s-family part has the same "$\delta$ hits many pools" issue as $H_j(\delta)$ in DENSITY4_PROOF.

**[exact computation]** ([density4_wr.log](density4_wr.log)). For each row, the script takes every pool $j$ and every drawn wheel pair (deduplicated by $\delta$), and also every *realizable* $\delta=\sigma_j\Delta+e$ ($0\le\Delta<P$, $e\in\{0\}\cup\pm\mathrm{diff}(D_j)$, $\delta\ge1$). It reports $\max_\delta\sum_{j'}\mathrm{rr}_{j'}(\delta)$ and how many pools attain it.

| layout | k | max Σrr, drawn pairs | max Σrr, realizable δ | most pools with rr > 0 at a pool's max | max Σwr, drawn pairs |
|---|---|---|---|---|---|
| logged L=6 | 2 / 4 / 8 | 20 / 20 / 22 | 20 / 21 / 22 | 1 / 2 / 2 | 1 / 2 / 3 |
| logged L=8 | 2 / 4 | 2 / 20 | 20 / 20 | 1 / 1 | 2 / 3 |
| logged L=10 | 2 / 4 | 20 / 20 | 20 / 20 | 1 / 1 | 3 / 2 |
| greedy rulers, L=6, P=9216 | 8 / 16 | 20 / 20 | 22 / 22 | 2 / 2 | 3 / 3 |

(Per-pool rows are in the log. "Greedy" uses DENSITY4_PROOF Lemma 1's rulers in place of `draw_labels`, which is too slow beyond $k\approx8$, together with the new $\omega$, seeded positions and `draw_region` regions.) In every row the maximum is one pool's s-family (20) plus at most one other pool contributing 1 or 2. No δ in these layouts hits two s-families. Going from $k=8$ to $k=16$ did not raise the maximum. That the non-s-family count $N(\delta)$ stays $O(1)$ for larger $k$ is [heuristic].

## 4. The check script

[density4_wr.py](density4_wr.py) (stdlib; imports `density4_random` and `density4_rulers`, so run it in the repo checkout) asserts the following, with 0 failures:

- the separation of §1 for every pool, and the width bound;
- that the logged rows' rulers equal those in density4_random.log;
- for every pool $j$, every distinct wheel-pair difference $\delta$ of pool $j$ and every $j'\neq j$: the direct count of wr equals Lemma A1's formula; wr $\le6n_R$; wr $>0$ only if $S_{j'}<S_j$ (A4); the direct count of rr equals Lemma B1's formula (for $a=0$ the script evaluates B1's case formula from $B-B$, the residue of $\delta$ mod $s$ and the ordered $B+B$ multiplicities; it does not recount pairs); and rr is at most B1's case bound. From 30 k (L=6, k=2) to 3.8 M (greedy k=16) $(\delta,j')$ cases per row; the counts are in the log;
- for the drawn pair with the largest wr: $C(\delta)$ and the exact $\mathbb E=(w/P)C$, the mean over 1000 seeded uniform position draws (asserted within 5 standard errors of the exact value and below $6n_Rw/P$), and the empirical tail against Lemma A3 at three thresholds.

In the E-checks, $C(\delta)$ is 2–13 and the drawn wr is 1–3, against the bound $6n_R=480$, so A2's constant is far from tight on these layouts.

**Runtime:** `python3 -IB density4_wr.py > density4_wr.log`: 3 min 0 s wall (177 s CPU) on a shared host (load ≈ 17 on 4 cores), peak RSS 61 MB (first run before the $a=0$ formula change: 4 min 51 s; the log is byte-identical). Log sha256 `a10f84b6…`. Seeds are fixed strings, so the log is deterministic.

## What remains [open]

1. A $k$-free *worst-case* bound for $\sum_{j'}\mathrm{wr}_{j'}$ (A4 leaves a factor $\#\{j':S_{j'}<S_j\}$) and for $N(\delta)$ in B2. Both are the same kind of question as item 1 ($H_j(\delta)$, P6l), and a layout chosen there (common-length rulers, slots with no common multiples) should be checked against these two terms as well.
2. The s-family term of B2 (up to $10h(h+1)$) can exceed $T$ in principle. A layout fix would be helper steps $s_{j'}$ chosen so that no wheel-pair $\delta$ of another pool is $s_{j'}b$ with $b\in B-B$. Not done. A *common* helper step does **not** help: it aligns every pool's s-family at once (B2's injectivity needs distinct steps). For example, greedy $k=16$ with the common step $s=694$ (one more than the largest $S$): $\delta=6940=694(B_3-B_2)=694(34-24)$, and $6940=41\cdot169+(12-1)$ is a realizable wheel difference of pool 0 (ruler $\{0,1,3,7,12,20\}$, slot 41, $\Delta=169<P$), and each of the 15 other pools would contribute 20.
3. Rerunning the DENSITY4_RANDOM $k\ge2$ rows under the new $\omega$ (§1) was not done.

Item 2 is addressed in [DENSITY4_STEPS](DENSITY4_STEPS.md): with distinct prime helper steps $s_j>\max(S_j,B_h)$, at most one pool has an s-family at any $\delta$, and B2 becomes $\sum_{j'\ne j}\mathrm{rr}_{j'}(\delta)\le20+2(h+1)N(\delta)$.

[DENSITY4_RANDOM_WR](DENSITY4_RANDOM_WR.md) settles item 3: all 7 logged $k\ge2$ rows pass at their logged $(h,P)$ under the fixed $\omega$ with every DENSITY4_RANDOM assertion, $t$ unchanged, $M$ up by at most 6%, and $t/(MV)^{1/3}$ (from the integer $t$, $M$, $V$) down in every row, by at most $0.000728323$ (at most $1.9112\%$, both rounded up; the maximum is at $L=10$, $k=2$) [exact computation].

[DENSITY4_NWR](DENSITY4_NWR.md) measures item 1 for greedy layouts up to $k=32$: $\max N(\delta)\le3$ and worst-case $\Sigma\mathrm{wr}\le20$ there, but the number of pools reaching one $\delta$ grows (11 at $k=32$), and no $k$-free bound is proved [exact computation; open].
