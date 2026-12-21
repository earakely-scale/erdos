# DENSITY4_NOH6_MONO: why two NOH6 rows fail at density4_random's $P$, and a position rule that fixes it (Erdős #530, BOUND part P6w)

[DENSITY4_NOH6](DENSITY4_NOH6.md) (P6s) builds its slot rule's layout at density4_random's own accepted $P$. Rows $(L,k)=(6,8)$ and $(10,2)$ are then rejected: 15 same-position wheel pairs, all in one wheel row of one pool, reach load $\ge T$ (max $37$ with $T=36$; max $101$ with $T=100$). At the searched $P$ they are accepted. NOH6 left the cause **[open]**. This note answers it.

**Answer.** The extra load comes from 3-term arithmetic progressions in the pool's position set. A same-position pair in the row at position $p$ has load $(w-1)+2A_j(p)+[e\text{ is a wheel-edge length}]$, where $A_j(p)$ counts the 3-term APs of $\mathrm{pos}_j$ centred at $p$. In both rejected rows exactly one row has $A_j(p)=2$; everywhere else, in all seven rows, $A\le1$. The rule's congruence conditions say nothing about APs, so this depends only on the random position draw. $P$ enters only through the seed and through the AP density. Adding the condition "$A_j(p)\le1$ for every position" fixes both rows and leaves the other five rows unchanged.

Notation is DENSITY4_NOH6's: pool $j$ has ruler $D_j=\{0<\dots<S_j\}$ (Sidon with doubles), slot $\sigma_j$, positions $\mathrm{pos}_j$ ($|\mathrm{pos}_j|=w=T-h$, $h=3$), and wheel sites $\omega_j+\sigma_jq+d$. The load of a pair is the number of additive four-sets of the host that contain it (`density4_random.initial_loads`).

## Lemma 1 [proved on paper]

Suppose $\sigma_j\ge2S_j+1$. Take the row of pool $j$ at position $p$ and two of its sites $x=\omega_j+\sigma_jp+d_1$, $y=\omega_j+\sigma_jp+d_2$ with $d_1<d_2$, and $e=d_2-d_1$. Let
$$A_j(p)=\#\{\{q,q'\}\subseteq\mathrm{pos}_j:\ q<p<q',\ q+q'=2p\}.$$
Then exactly $(w-1)+2A_j(p)$ additive four-sets $\{x,y,u,v\}$ have $u,v$ both wheel sites of pool $j$.

*Proof.* Write $u=\omega_j+\sigma_jq+a$ and $v=\omega_j+\sigma_jq'+b$ with $q,q'\in\mathrm{pos}_j$ and $a,b\in D_j$. A four-set $\{x,y,u,v\}$ is additive if its elements split into two pairs with equal sums. Up to swapping $u$ and $v$, there are two cases.

(ii) $x$ is paired with $u$ and $y$ with $v$: $x+u=y+v$, that is, $u-v=e$. Then $\sigma_j(q-q')=e-(a-b)$, and the right side has absolute value $\le2S_j<\sigma_j$, so $q=q'$ and $a-b=e=d_2-d_1$. In a Sidon set, differences determine their pair, so $a=d_2$ and $b=d_1$. Thus $\{u,v\}$ is the copy of $\{x,y\}$ in another row $q\ne p$ ($q=p$ would give $\{u,v\}=\{x,y\}$). This gives $w-1$ four-sets.

(i) $\{x,y\}$ against $\{u,v\}$: $x+y=u+v$. Then $\sigma_j(2p-q-q')=(a+b)-(d_1+d_2)$, and again $|{\rm RHS}|\le2S_j<\sigma_j$. So $q+q'=2p$ and $a+b=d_1+d_2$. Since $D_j$ is Sidon with doubles, $\{a,b\}=\{d_1,d_2\}$. If $q=q'$ then $q=p$ and $\{u,v\}=\{x,y\}$, which is not a four-set. So $q\ne q'$, and $\{q,q'\}$ is one of the $A_j(p)$ APs centred at $p$. Each AP gives two four-sets: $\{u,v\}=\{(q,d_1),(q',d_2)\}$ or $\{(q,d_2),(q',d_1)\}$. These are distinct.

The four-sets of (ii) have $u,v$ in one row and those of (i) have them in two rows, so the two families are disjoint. In total there are $(w-1)+2A_j(p)$. $\square$

The hypothesis $\sigma_j\ge2S_j+1$ holds both for NOH6's slots ($\sigma_j=c\,u_j$ with $c=2S_{\max}+1$) and for density4_random's ($\sigma_j=2S_j+1$). So Lemma 1 applies to both layouts.

## Exact split on all seven rows [exact computation]

[density4_noh6_mono.py](density4_noh6_mono.py) imports `density4_noh6` and `density4_random` unchanged. It builds each row's NOH6 layout at density4_random's accepted $P$ (`density4_noh6.make_host`, $h=3$, seed 1, which is the layout of NOH6's fixed-$P$ table) and its `BlockRefiner`. For **every** same-position wheel pair ($15\cdot kw$ pairs per row: 990 to 5,820) it splits the pair's four-sets by the other two sites $u,v$:

| class | meaning | asserted count |
|---|---|---|
| within-pool ww, parallel | $u,v$ in one other row, $v-u=e$ | $w-1$ |
| within-pool ww, AP | $u+v=x+y$, rows $q+q'=2p$ | $2A_j(p)$ |
| within-pool rr | both region sites (record marks, helpers) | $[e\in\text{wheel-edge lengths}]$ (the record mark of length $e$) |
| within-pool wr | one wheel and one region site of pool $j$ | $0$ |
| cross-pool | $u$ or $v$ in another pool (this includes every $\Delta=0$ event) | $0$ |

All five assertions hold on every same-position pair of all seven rows. So on these layouts the load is exactly $(w-1)+2A_j(p)+[e\text{ edge}]$, and since each row has 10 edge differences among its 15, the row's maximum is $w+2A_j(p)$. The script also asserts that the layout's max same-position load is $w+2\max A$, and that the pairs with load $\ge T$ are exactly the same-position pairs with $(w-1)+2A_j(p)+[e\text{ edge}]\ge T$.

**Corollary.** With $h=3$ ($T=w+3$), these pairs pass the initial-load test iff their load $(w-1)+2A_j(p)+[e\text{ edge}]$ is $\le T-1=w+2$, i.e. iff $2A_j(p)+[e\text{ edge}]\le3$, i.e. iff $A_j(p)\le1$ (with $A_j(p)=1$ and an edge the load is $w+2=T-1$, which passes). On these rows this is exactly the rule's failure mode. (The pure-ww part is Lemma 1. The rr, wr and cross-pool counts are exact computation on these layouts only.)

### The two rejected rows

| $L$ | $k$ | $P$ | pool | row position $p$ | APs centred at $p$ | loads of the 15 pairs |
|---|---|---|---|---|---|---|
| 6 | 8 | 9,216 | 4 | 6,344 | $(3491,9197)$, $(5021,7667)$ | 10 pairs at $32+4+1=37$, 5 at $32+4=36$ |
| 10 | 2 | 51,200 | 0 | 31,646 | $(27737,35555)$, $(27999,35293)$ | 10 pairs at $96+4+1=101$, 5 at $96+4=100$ |

All 30 pairs are listed in the log, with their sites, $\delta=e$, and the split (par / ap / rr / wr / cross). The maxima $37$ and $101$ are NOH6's logged values. One precision for NOH6's table: the 15 rejected pairs are 10 at $T+1$ and 5 at exactly $T$, the five non-edge differences, which have no record mark. The search rejects loads $\ge T$, so all 15 count.

**Which class supplies the extra load.** It is the within-pool ww AP class: $+4=2\cdot2$ from the two APs. Pairs with $A_j(p)=1$ have $+2$, which is already in the accepted maxima $35=33+2$, $63=61+2$, $99=97+2$. So the step from $T-1$ to $T+1$ is the second AP through the same centre. It is not a cross-pool, wr or $\Delta=0$ effect; those are $0$ on every same-position pair.

### Why it depends on the draw, not on $P$

- **[exact computation]** $\max_{j,p}A_j(p)$ for each layout (histograms in the log):

| $L$ | $k$ | NOH6 at random's $P$: $P$, $\max A$, pairs $\ge T$ | NOH6 at searched $P$: $P$, $\max A$ | density4_random at its $P$: $\max A$ |
|---|---|---|---|---|
| 6 | 2 | 4,608: 1, 0 | 2,304: 1 | 1 |
| 6 | 4 | 9,216: 1, 0 | 2,304: 1 | 1 |
| 6 | 8 | 9,216: **2, 15** | 4,608: 1 | 1 |
| 8 | 2 | 65,536: 1, 0 | 16,384: 1 | 1 |
| 8 | 4 | 32,768: 1, 0 | 16,384: 1 | 1 |
| 10 | 2 | 51,200: **2, 15** | 25,600: 1 | 1 |
| 10 | 4 | 204,800: 1, 0 | 51,200: 1 | 1 |

  For the searched NOH6 layouts the script asserts that the logged same-position maximum in density4_noh6.log equals $w+2\max A$. For density4_random's layouts it prints $\max A$ beside the logged maximum; both are consistent with $w+2\cdot1$. That part is a consistency check only: the full split is not rerun on those layouts.
- **[proved on paper]** The rule fixes $\mathrm{pos}_j$ only up to congruences ($\mathrm{pos}_j$ pairwise distinct mod each other pool's prime $u_{j'}$). That says nothing about $q+q'=2p$, since an AP $q,p,q'$ with common difference $g\not\equiv0\pmod{u_{j'}}$ has three distinct residues. $A_j(p)$ is a function of the drawn set alone. $P$ enters in two ways: through the seed string (`density4_noh6:…:{P}:…`), so each $P$ gets a different deterministic draw (distinct seeds give fresh layouts; nothing here proves the draws independent), and through the AP density.
- **[heuristic, model estimate]** Model $\mathrm{pos}_j$ as a uniform random $w$-subset of $\{0,\dots,P-1\}$, ignoring the congruence condition. The expected number of pairs of distinct APs with a common centre is about $\sum_j\sum_p\frac wP\binom{n_p}{2}(w/P)^4\approx k\,w^5/(24P^2)$, with $n_p=\min(p,P-1-p)$; by Markov's inequality this is an upper bound on the model probability of any double centre. At density4_random's $P$ it is $0.016$–$0.27$ per row ($0.154$ at $(6,8)$, $0.273$ at $(10,2)$); the exact model count $k\binom w5\big/\binom P5\cdot\sum_p\binom{n_p}2$ is $0.014$–$0.25$ ($0.0139$ at $(8,2)$, $0.112$ at $(6,8)$, $0.246$ at $(10,2)$); at the searched (smaller) $P$ it is $0.26$–$1.23$. The expected number of APs, $k\,w^3/(4P)$, is $1.7$–$8.9$ per row at density4_random's $P$, against 2–11 rows with $A=1$ observed. So in this model a double centre is a modest-probability event at each grid $P$ (not a likely one at density4_random's $P$), and its bound falls like $P^{-2}$ without reaching $0$. This is a model estimate for this failure mode only: it does not prove anything about the seeded draws. It is consistent with what the computation shows, that a larger $P$ gives a different draw which can fail, so acceptance is not monotone in $P$.

## A fix: the midpoint rule [proved on paper + exact computation]

**Midpoint rule.** In addition to NOH6's rule, no position of a pool is the centre of two 3-term APs of that pool's positions: $A_j(p)\le1$ for all $j$ and $p\in\mathrm{pos}_j$.

- **[proved on paper]** Under the midpoint rule, Lemma 1 bounds the within-pool ww load of every same-position pair by $w+1$. Satisfiability is easy: $\{0,\dots,w-1\}$ has $A(p)$ up to $\lfloor (w-1)/2\rfloor$, but a 3-AP-free set (for example a Behrend- or greedy-type set inside $\{0,\dots,P-1\}$, $P\gg w$) has $A\equiv0$. The script's random greedy draw, described next, succeeded on all seven rows, on $(6,8)$ only after a retry: a pool got stuck at prime base $33$ and NOH6's existing retry redrew all pools at base $42$ (the same primes $43$–$73$ as NOH6's own run at this $P$).
- **[exact computation]** The script patches `density4_noh6.draw_positions` with a version that also rejects a candidate if it would give some position (old or new) a second AP centre. Everything else is unchanged: the same seeded stream, the same congruences, and the same fallback to a full scan. Candidates that the old rule accepted and the new one accepts are the same draws. Then `density4_noh6.at_fixed_P` runs unchanged on all seven rows at density4_random's $P$. It reruns NOH6's per-pair checks ($h_6=h_1=0$, no $\Delta=0$ event, realised cross-pool ww load $0$), then the search's initial-load test, then the lex replay.

| $L$ | $k$ | $P$ | verdict | max same-pos. load | $\max A$ | $M/M_{\rm random}$ | ratio (random) |
|---|---|---|---|---|---|---|---|
| 6 | 2 | 4,608 | accepted (lex certified, end 122 < 216) | 35 | 1 | 22.81 | 0.0146 (0.0415) |
| 6 | 4 | 9,216 | accepted (end 108 < 216) | 35 | 1 | 36.00 | 0.0077 (0.0253) |
| 6 | 8 | 9,216 | **accepted** (end 130 < 216) | 35 | 1 | 51.59 | 0.0070 (0.0259) |
| 8 | 2 | 65,536 | accepted (end 155 < 512) | 63 | 1 | 62.98 | 0.0070 (0.0277) |
| 8 | 4 | 32,768 | accepted (end 212 < 512) | 63 | 1 | 66.06 | 0.0062 (0.0250) |
| 10 | 2 | 51,200 | **accepted** (end 346 < 1000) | 99 | 1 | 100.74 | 0.0082 (0.0381) |
| 10 | 4 | 204,800 | accepted (end 269 < 1000) | 99 | 1 | 102.95 | 0.0038 (0.0179) |

All 7 rows are accepted. The 5 previously accepted rows draw exactly the same positions: no candidate there made a second AP. So their lines (slots, max loads, $M$, end loads, ratio) equal NOH6's fixed-$P$ lines. On $(6,8)$ and $(10,2)$, $M$ and the ratio also equal NOH6's fixed-$P$ values, because the slots are unchanged and the largest position did not move. The fix costs nothing in $M$ on these rows. It does not change NOH6's verdict on the ratio: the rule's layouts remain worse than density4_random's at every row.

## Reproducing

`python3 -IB density4_noh6_mono.py > density4_noh6_mono.log` (stdout only; per-part row times go to stderr). Wall time **5 min 2 s** on a shared 4-core host (load about 9), peak RSS **306 MiB** (313,364 KiB, `/usr/bin/time -v`). A second run gave a `cmp`-identical log (sha256 `986c26d4dc34c23c…`).

## Claims

- [proved on paper] Lemma 1 (within-pool ww load of a same-position pair $=(w-1)+2A_j(p)$ whenever $\sigma_j\ge2S_j+1$). NOH6's congruence rule does not constrain $A_j$. Under the midpoint rule the ww part is $\le w+1$.
- [exact computation] On all 7 NOH6 layouts at density4_random's $P$: the full split (par $=w-1$, ap $=2A$, rr $=$ edge indicator, wr $=$ cross $=0$) on every same-position pair. The 15 pairs of $(6,8)$ and $(10,2)$, with their loads and APs. $\max A$ for the searched NOH6 layouts and density4_random's layouts. With the midpoint rule, all 7 rows are accepted at density4_random's $P$.
- [heuristic] The $k\,w^5/(24P^2)$ model estimate (an upper bound on the model probability of a double centre). [exact computation] Acceptance is not monotone in $P$ on these rows.
- [proved on paper] The within-pool rr count equals the edge indicator and wr vanishes. [exact computation] Seed 7 gives a wheel pair with 20 cross-pool region completions. [open] The midpoint rule's effect on the other load classes beyond these rows. [Proof and counterexample](DENSITY4_NOH6_SPLIT.md)
- [proved on paper] A two-position wheel pair can exceed the threshold even with no three-term progressions of positions. [Two-position formula and witness](DENSITY4_NOH6_TWOPOS.md)
