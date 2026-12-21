# DENSITY4_STEPS: helper steps with at most one s-family per δ (Erdős #530, BOUND part P6t)

This note handles item 2 of "What remains" in [DENSITY4_WR](DENSITY4_WR.md). WR Lemma B2 bounds the region–region cross load by $10h(h+1)+2(h+1)N(\delta)$. The $10h(h+1)$ part ($=120$ at $h=3$, above $T=36$ at $L=6$) comes from one $\delta$ being $s_{j'}b$ for up to $h(h+1)/2$ pools at once. Here the helper steps are changed so that this cannot happen, and the s-family part drops to $20$. The note does **not** bound $N(\delta)$ (WR item 1), does not close P6, and claims no value of $P$.

Notation is DENSITY4_WR's. Pool $j$ has ruler $D_j$ with maximum $S_j$, record lengths $\ell_e\in\mathrm{diff}(D_j)\subseteq[1,S_j]$ ($e=0..9$), $B=\{B_0<\dots<B_h\}$ with $B_i=2qi+(i^2\bmod q)$ ($q=$ `next_prime(h+1)`; Sidon with doubles; $B_0=0$), helper step $s_j$, $\mathrm{bw}_j=S_j+2s_jB_h$, $\mathrm{Rr}_j=2\mathrm{bw}_j+1$, and $\rho_j=\mathrm{Rr}_j\max A_j+\mathrm{bw}_j$. An *s-family pair* of pool $j'$ at $\delta$ is a left–left or right–right pair of one record, so $\delta=s_{j'}b$ with $b\in(B-B)_{>0}$. At $h=3$, $B=\{0,11,24,34\}$.

## 1. The rule

**STEPS rule.** Take the pools in order $j=0,1,\dots,k-1$. Let $s_j$ be the least prime $>\max(S_j,B_h)$ that no earlier pool uses. (WR and DENSITY4_RANDOM use $s_j=S_j+1$.) Everything else is `make_pool`'s with WR's position-independent $\omega_j$. Since $\mathrm{Rr}_j$ changes, the block index set $A_j$ is redrawn by `draw_region` with the new offsets.

## 2. Lemma B1 under the new steps [proved on paper]

WR's proof of B1 uses only the following facts about $s=s_j$:

1. $\ell_e\not\equiv0\pmod s$, and the ten $\ell_e$ are pairwise distinct mod $s$.
2. Every offset in $\tau_e=\{-sB_i\}\cup\{\ell_e+sB_i\}$, shifted by $c=sB_h$, lies in $[0,\mathrm{bw}]$, and every right site exceeds every left site.
3. $\mathrm{Rr}=2\mathrm{bw}+1$, so $\delta=\mathrm{Rr}\,a+f$ with $|f|\le\mathrm{bw}$ is unique.

(1) holds because $1\le\ell_e\le S_j<s_j$, so the $\ell_e$ are distinct nonzero residues. (2): left offsets $-sB_i+c\in[0,sB_h]$, right offsets $\ell_e+sB_i+c\in[sB_h+1,S_j+2sB_h]=[sB_h+1,\mathrm{bw}]$. (3) is the definition. So **B1 holds verbatim for the new steps.** Its case bounds are unchanged: a same-record $\delta$ carries exactly 20 pairs if $s\mid\delta$ and $\delta/s\in(B-B)_{>0}$, at most 2 if $\delta\equiv\ell_e\pmod s$, and otherwise 0. A cross-record $\delta$ carries at most $2(h+1)$ pairs. The left–left / left–right split uses only $s\nmid\ell_e$. That an s-family $\delta$ carries no other pair of the pool follows from (1): left–right differences are $\equiv\ell_e\not\equiv0$, and cross-record differences exceed $\mathrm{bw}\ge sB_h$.

The script asserts (1) for every pool. For every drawn wheel-pair $\delta$ of every other pool, it asserts that the direct pair count equals B1's formula (`density4_wr.rr_formula`).

**Changed constants [proved on paper].** $\mathrm{bw}_j$ grows from $S_j+2(S_j+1)B_h$ to $S_j+2s_jB_h$, so the ratio of the new to the old value is at most $s_j/(S_j+1)$. $\mathrm{Rr}_j$ changes by the same factor up to $+1$. Since $\mathrm{Rr}_j=2\mathrm{bw}_j+1$, exactly $2\rho_j+1=\mathrm{Rr}_j(2\max A_j+1)$, so $(2\rho_j^{\rm new}+1)/(2\rho_j^{\rm old}+1)=(\mathrm{Rr}_j^{\rm new}/\mathrm{Rr}_j^{\rm old})\cdot(2\max A_j^{\rm new}+1)/(2\max A_j^{\rm old}+1)$ ($A_j$ redrawn); the ratio of $\rho_j$ itself differs from this by the additive $\mathrm{bw}_j$ term. On the wheel side nothing changes: $\sigma_j$, $\mathrm{pos}_j$ and $\overline W_j$ are the same, and $\omega_j=\max(\overline W_j,\rho_j)+\rho_j+1$. The width becomes $\omega_j+\overline W_j$, which changes only through $\rho_j$. Host placement keeps WR's rule: pool $j$ sits at $1+R\,a_j$ with $R=2\max_j\text{width}_j+1$ (reserved widths) and the same Erdős–Turán indices. The log reports two extents. The **occupied** $M=\max_j(1+R\,a_j+\max\text{wheel}_j)$, where $\max\text{wheel}_j=\omega_j+\sigma_j\max\mathrm{pos}_j+S_j$ (every region site is $\le\rho_j<\omega_j$, asserted). The **reserved endpoint** is $\max_j(1+R\,a_j+\text{width}_j)$, i.e. wheel slots up to position $P-1$. WR §2 (Lemmas A1–A4, wr) uses only that the region has $n_R$ sites in $[0,\rho_j]$ and the separation of §1 there, so it holds unchanged with the new $\rho_j$.

*Size of $s_j$.* At most $j$ primes are taken before pool $j$, so $s_j\le p_{\pi(X_j)+j+1}$ with $X_j=\max(S_j,B_h)$ [proved on paper, by counting]. In the logged rows every pool with $S_j\ge B_h$ has $s_j\le1.086(S_j+1)$ (worst: $S=116$, $s=127$). Pools with $S_j<B_h=34$ get $s_j\ge37$, which is up to $1.76(S_j+1)$ ($S=20$) [exact computation]. *Obstruction [proved on paper].* $s_j=(1+o(1))S_j$ cannot hold for every pool when the rulers have $S_j=O(k)$, e.g. the greedy rulers. The $k$ steps are distinct primes, so $\max_{j<k}s_j\ge p_k$. DENSITY4_PROOF Lemma 1 gives $\max_{j<k}S_j\le150k-34$ for the greedy rulers. Hence $\max_{j<k}s_j/S_j\ge p_k/(150k-34)\to\infty$ (as $p_k\sim k\ln k$). Whether the host size $M$ keeps DENSITY4_RANDOM's scaling under this rule is left [open] (§What remains, item 3).

## 3. At most one s-family per δ [proved on paper]

**Lemma S1.** Under the STEPS rule, the sets $F_{j'}=\{s_{j'}b:b\in(B-B)_{>0}\}$ are pairwise disjoint.

*Proof.* Suppose $s_{j'}b=s_{j''}b'$ with $j'\ne j''$ and $b,b'\in(B-B)_{>0}$. Then $s_{j'}\mid s_{j''}b'$. The steps are distinct primes, so $s_{j'}\nmid s_{j''}$, hence $s_{j'}\mid b'$. But $0<b'\le B_h-B_0=B_h<s_{j'}$. Contradiction. $\square$

**Lemma S2 (replaces WR B2).** For every pool $j$ and every $\delta\ge1$,
$$\sum_{j'\ne j}\mathrm{rr}_{j'}(\delta)\le20+2(h+1)\,N(\delta),$$
where $N(\delta)$ is the number of pools $j'\neq j$ that have a region pair at difference $\delta$ that is not an s-family pair. (For $h\le9$ every pool's contribution is at most $\max(20,2(h+1))=20$. With $N(\delta)\le k-1$ this gives no $k$-free bound. That is WR item 1, still [open].)

*Proof.* By S1, at most one $j'$ has $\delta\in F_{j'}$. That pool contributes exactly 20 pairs (B1, $a=0$, $s\mid\delta$) and no other pair (§2). Every other pool with $\mathrm{rr}_{j'}(\delta)>0$ counts in $N(\delta)$ and contributes at most $\max(2,2(h+1))=2(h+1)$ by B1. $\square$

Against WR B2, the s-family part drops from $10h(h+1)$ (=120 at $h=3$) to 20 (< $T=36$ at $L=6$). The non-s-family part is unchanged.

**Why primes and not just distinct steps.** For distinct composite steps, $s_{j'}b=s_{j''}b'$ is possible. At $h=3$, $(B-B)_{>0}=\{10,11,13,23,24,34\}$, and the old steps $S+1=55$ and $50$ (rulers with $S=54$ and $S=49$) give $55\cdot10=50\cdot11=550$, two s-families at one $\delta$. (This is arithmetic. No logged layout has these two $S$ together.) WR's B2 allows up to $h(h+1)/2$ such coincidences, and the common step attains them all (WR item 2's $k=16$ example at $\delta=6940$). Under the STEPS rule no pool has an s-family at $6940$ in that layout (log, last line) [exact computation].

## 4. Computation [exact computation]

[density4_steps.py](density4_steps.py) imports `density4_wr` and `density4_random` unchanged. For each of WR's 9 rows (the 7 logged DENSITY4_RANDOM $k\ge2$ rows and greedy $k=8,16$ at $L=6$, $P=9216$), it builds WR's layout exactly (`density4_wr.layout_logged` / `layout_greedy`, rulers asserted against density4_random.log). It then builds the new layout with the **same rulers and positions** and STEPS-rule steps, and redraws the regions from `Random("density4_steps:<row>")`. For both layouts it computes, for every pool $j$, every distinct drawn wheel-pair $\delta$ of pool $j$ and every $j'\ne j$, the direct count $\mathrm{rr}_{j'}(\delta)$, and asserts that it equals B1's formula. From 30,286 (L=6, k=2) to 3,789,630 (greedy k=16) $(\delta,j')$ cases per layout. It asserts for the new layout:

- S1 for all $\delta$: the $F_{j'}$ are pairwise disjoint, and each pool has exactly 20 region pairs at each $\delta\in F_{j'}$;
- at every drawn wheel-pair $\delta$: at most one s-family hit, and $\sum_{j'}\mathrm{rr}_{j'}(\delta)\le20+8N(\delta)$ ($h=3$).

0 failures. Old → new, max over the pools of each row ([density4_steps.log](density4_steps.log)):

| row | k | steps new | max Σrr, drawn pairs | max Σrr, realizable δ | max Σwr, drawn pairs | occupied M ratio |
|---|---|---|---|---|---|---|
| logged L=6 | 2 | 37, 59 | 20 → 20 | 20 → 20 | 1 → 0 | 1.175 |
| logged L=6 | 4 | 37, 53, 107, 199 | 20 → 20 | 21 → 21 | 2 → 2 | 1.007 |
| logged L=6 | 8 | 37 … 313 | 22 → 22 | 22 → 22 | 3 → 2 | 0.996 |
| logged L=8 | 2 | 37, 59 | 2 → 4 | 20 → 20 | 2 → 2 | 1.001 |
| logged L=8 | 4 | 37, 71, 109, 191 | 20 → 20 | 20 → 21 | 3 → 2 | 1.004 |
| logged L=10 | 2 | 37, 59 | 20 → 20 | 20 → 20 | 3 → 2 | 0.999 |
| logged L=10 | 4 | 37, 59, 127, 181 | 20 → 20 | 20 → 20 | 2 → 2 | 0.997 |
| greedy L=6, P=9216 | 8 | 37 … 331 | 20 → 20 | 22 → 22 | 3 → 2 | 1.055 |
| greedy L=6, P=9216 | 16 | 37 … 701 | 20 → 22 | 22 → 22 | 3 → 3 | 0.980 |

Per-pool $\rho_j$ and width ratios are in the log: $\rho_j$ ratio 0.82–1.58 (largest for the pools with $S_j<34$, where $s_j=37$), width ratio 0.97–1.28.

**What the numbers say.** The old layouts already had at most one s-family hit per drawn $\delta$, and their $F_{j'}$ were already pairwise disjoint ("old=1" in every row). So the overall measured maximum does not move: it is 22 in both layouts, i.e. at most one pool's s-family (20) plus at most 2 from non-s-family pools. Individual row maxima do move, both ways, because the regions are redrawn: max Σrr over drawn pairs goes 2 → 4 (L=8, k=2) and 20 → 22 (greedy k=16), max Σrr over realizable δ goes 20 → 21 (L=8, k=4), and max Σwr drops in five rows and is unchanged in four (table above). The gain is the **worst case**: WR's B2 allowed 120 at $h=3$, and S2 allows 20 plus the $N(\delta)$ term. Occupied $M$ changes by −2% to +18%, and the reserved endpoint by the same ratios to 4 decimals. The +18% is the $k=2$, $L=6$ row (occupied $M$ 18,625,473 → 21,890,999). There pool 1 (steps 55 → 59) has the largest width in both layouts, so pool 1 fixes $R$ and holds the largest site. The ratio is pool 1's width ratio 1.175. Pool 0's $\rho$ grows 39% ($s_0$: 29 → 37), but pool 0 affects neither $R$ nor the endpoint. In every row, the pool that fixes $R$ also holds the largest site: the last pool $k-1$.

**Runtime:** `python3 -IB density4_steps.py > density4_steps.log`: 3 min 58 s wall (237 s CPU) on a shared host, peak RSS 62 MB. Log sha256 `cecfd3a5…`. Seeds are fixed strings, so the log is deterministic.

## What remains [open]

1. $N(\delta)$: a $k$-free worst-case bound on the number of pools with a non-s-family region pair at $\delta$ (WR item 1; the same kind of question as $H_j(\delta)$, P6l).
2. The within-pool load tests and replays of DENSITY4_RANDOM under the new steps (and WR's $\omega$) were not rerun. The within-pool region four-sets depend on $s_j$, and only B1 was re-checked here.
   *Update (P6y):* [DENSITY4_RANDOM_STEPS](DENSITY4_RANDOM_STEPS.md) replays the 7 logged $k\ge2$ rows under these steps and WR's $\omega$: all pass at their logged $P$ [exact computation].
3. The host size: whether $M$ keeps DENSITY4_RANDOM's $k^3P$ scaling under the STEPS rule. $s_j=(1+o(1))S_j$ for all pools is ruled out (§2 obstruction: $\max s_j/S_j\ge p_k/(150k-34)\to\infty$), so a bound would have to absorb a $\max_j s_j/S_j$ factor or change the rulers. [DENSITY4_HOSTM](DENSITY4_HOSTM.md) (P6x) bounds $M$ with the step entering only through $s^*/(X+1)=O(\log k)$ on the $\rho$-term.
