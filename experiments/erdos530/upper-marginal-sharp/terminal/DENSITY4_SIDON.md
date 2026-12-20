# DENSITY4_SIDON: Sidon wheel positions in the DENSITY4 layout (Erdős #530, BOUND part P6m)

Follow-up to [DENSITY4_WHEEL](DENSITY4_WHEEL.md) (P6e). With uniform random wheel positions the class "wheel same position" forces $P^*\asymp w^{5/2}$. P6e proves that Sidon positions give $a(p)\le1$, so that class can never reject at $k=1$. This note runs the same hosts with Sidon positions. It does **not** claim $P=O(T)$, $t=\Theta((MV)^{1/3})$, or that P6 is closed.

## Summary

- **[exact computation]** At $k=1$ Sidon positions remove every rejection: the first grid $P$ at which the construction has a Sidon $w$-set is accepted, at $L=6,8,10$ (Part 1) and for seeds 1–5 at $L=6,8$ (Part 2). That $P$ is $1.06\,w^2$ ($L=6$), $1.10\,w^2$ ($L=8$), $1.36\,w^2$ ($L=10$). The random-position $P^*$ of P6e is $0.7$–$2.8\times$ that at these sizes ($L=6$ seed 2 had 814), and grows like $w^{5/2}$ [P6e: bound proved, growth heuristic].
- **[exact computation]** At $k=2$ a new class binds: **marks with load $T+1$** (class `mark`, kind `mark!=T`). In every such mark the one extra four-set is a pair of **wheel rows at adjacent positions** ($dq=1$, a few $dq=2$) of the *other* block, at the mark's length. On the tested grid it does not go away as $P$ grows: at $L=8$, $k=2$, $h=3$ every grid point from $P=T\cdot2^6$ to $T\cdot2^{11}$ is rejected by 2–4 such marks (at $P=32768$ together with the row case below) (Part 1). This is a property of the construction, not evidence of $P$-independence in general: at $L=8$, $h=3$ the first prime is $p=61=w$, so for every $P\ge p^2-1=3720$ the code takes all 61 points of $uB$ inside one 3720-slot window, and a larger $P$ never spreads them over the larger interval (only the labels, region and collisions change). Wheel same position is clean at $k=2$ except in candidates where one label difference of one block is hit by several pairs of the other block (P6e's cross-pool term): then one label pair of every row of that block is bad, logged as 59–61 `wheel_same_position` bad pairs plus 6 `wheel_two_positions` (e.g. $L=8$, $k=2$, $h=3$, $P=32768$, where the block-1 mark $d=59=s_0$ meets the 6 block-0 pairs at $dq=1$, one per label, load $T+6$). Such candidates occur at scattered grid points, not only small $P$: 5 of the Part-1 rejections ($L=8$ and $L=10$, up to $P=102400$) and 9 of the 40 rejected Part-2 candidates at $L=8$, $k=2$; they set $P^*=8192$ for seeds 3 and 5 there. In 7 of those 9 the hit label difference is also a record length, giving one mark at load $T+6$; in the other 2 (seed 4 $P=5792$, seed 5 $P=16384$) it is not, and every mark has load $\le T+1$. Over all 58 rejected Part-2 candidates at $k=2$ the log counts 155 `mark!=T` marks: **148 at load $T+1$ and 7 at load $T+6$** (the log gives counts and each candidate's max mark load; the 7 candidates with max $T+6$ carry the 7, matching brisk-tern's independent replay).
- **[proved on paper]** Why: in block $j$, two rows at positions $q,q+dq$ give pairs at differences $s_j\,dq+D^{(j)}_b-D^{(j)}_a$, $s_j=2S_j+1$. For $dq=1$ these are 31 values in $[S_j+1,3S_j+1]$. A mark of block $j'\neq j$ has length a label difference of block $j'$, up to $S_{j'}$; block 1's labels are drawn after block 0's, so $S_1>S_0$ and many of its **10 record lengths** (the label differences on the 10 wheel edges, out of 15 label differences) lie in $[S_0+1,3S_0+1]$. By DENSITY3 Lemma 1 / P6e's identity the mark's load is $T$ plus the number of such pairs, so one hit rejects. For a uniform random $w$-subset of $[0,P)$, $\Pr[1\in\mathrm{pos}-\mathrm{pos}]=1-\binom{P-w+1}{w}/\binom{P}{w}$ (remove the $w-1$ mandatory gaps from a subset with no adjacent pair), $\approx1-e^{-w^2/P}$: 0.5962 at $w=61$, $P=4096$ (not $2w/P=0.0298$). It is small only once $P\gg w^2$, so the sparse scale is $P\gg w^2$, not $P\gg w$. A Bose set $B$ mod $n=p^2-1$ has every residue not divisible by $p+1$ as a difference exactly once, so every dilate $uB$ ($u$ a unit) has the cyclic difference 1 exactly once; our $w$-subsets of a window keep it unless that pair is dropped [heuristic for the subsets; the log shows it is usually kept]. That is why the rejection does not go away as $P$ grows.
- **[heuristic, not run]** Remedies: dilate pos by 2 or 3 (Sidon is kept, $P$ grows by that factor, then $dq\ge c$ and every two-row difference is $\ge c\,s_j-S_j=(2c-1)S_j+c$, above every mark length of block $j'$ once $S_{j'}<3S_j+2$ resp. $5S_j+3$). Not tested here.

## Construction ([proved on paper], asserted)

Bose (1942): $p$ an odd prime, $n=p^2-1$, $\theta$ a generator of $\mathrm{GF}(p^2)^*$; $B=\{a\in[0,n):\theta^a-\theta\in\mathrm{GF}(p)\}$ has $p$ elements and is Sidon mod $n$ (the script asserts $|B|=p$ and $p(p+1)/2$ distinct sums mod $n$). For a unit $u$ and any window $[r,r+P)$ with $P\le n$, the elements of $uB \bmod n$ in the window (cyclically, shifted to start at 0) form a Sidon set of integers. For each candidate $P$ the script tries primes $p\ge w$ and up to 400 seeded multipliers $u$; it takes a seeded random $w$-subset of the first window with $\ge w$ elements. `is_sidon(pos)`, $|pos|=w$ and $\max pos<P$ are asserted for every pos used, and again on every host built (`make_host_sidon`). If no $(p,u)$ works, the candidate is logged as "no Sidon w-set from the construction" and skipped. This construction needs $P\gtrsim w^2$; it is not an optimal Golomb ruler, so the "none" rows are a property of the construction, not of Sidon sets.

Everything else is P6a's host: `make_pool_sidon` is `density4_random.make_pool` with the random `pos` (still drawn, then discarded, so labels and region equal those of the random host with the same arguments) replaced. `density4_random.make_host/search` and `density4_wheel_load.make_host` are rebound at run time, so P6a's `replay` (all per-order assertions, the full four-set index check) and P6e's `analyse` (classifier, identity asserted on every pair) run unchanged. At $k=1$ the script asserts no wheel-same-position bad pair on every candidate; in Part 2 it asserts $a(p)\le1$ on every candidate.

## Part 1: P6a's search and replay, layout seed 1, grid $T\cdot2^i$ ([exact computation])

| $L,k$ | $T$ | Sidon: chosen $h$, $w$, $P$ | $P/T$ | $P/w^2$ | rejected (Sidon) | P6a random $P$ ($h=3$) | P6a $P/T$ |
|---|---|---|---|---|---|---|---|
| 6,1 | 36 | 3, 33, 1152 | 32 | 1.06 | none (576: no Sidon set) | 4608 | 128 |
| 6,2 | 36 | 3, 33, 4608 | 128 | 4.23 | 1152, 2304: marks ($dq=1$) | 4608 | 128 |
| 8,1 | 64 | 3, 61, 4096 | 64 | 1.10 | none (≤2048: no Sidon set) | 8192 | 128 |
| 8,2 | 64 | **6**, 58, 8192 | 128 | 2.44 | $h=3,4,5$: every $P\in[4096,131072]$ by marks ($dq=1,2$); $h=6$, 4096 | 65536 | 1024 |
| 10,1 | 100 | 3, 97, 12800 | 128 | 1.36 | none (≤6400: no Sidon set) | 12800 | 128 |
| 10,2 | 100 | **5**, 95, 51200 | 512 | 5.67 | $h=3,4$: every $P\in[12800,204800]$; $h=5$: 12800, 25600 by marks | 51200 | 512 |

Every chosen layout passes P6a's replay assertions for orders lex, revlex and seeds 1–5 (`same_as_lex=True`, max end-vertex load $<V$). $t/(MV)^{1/3}$: 0.0592, 0.0449, 0.0800, 0.0394, 0.0849, 0.0516 (log, `RESULT` lines). At $k=2$ the accepted layouts needed a larger $h$ ($L=8,10$), i.e. a Sidon draw that happened to avoid the colliding adjacent pair, not a larger $P$.

## Part 2: $\sqrt2$ grid, seeds 1–5, $h=3$ ([exact computation])

$P^*$ = least grid $P$ with a Sidon set and no bad wheel-same-position pair; $P_{\rm all}$ = least grid $P$ with no bad pair at all.

| $L,k$ | $w$ | Sidon $P^*$ (seeds 1–5) | Sidon $P_{\rm all}$ | P6e random $P^*$ ($k=1$) |
|---|---|---|---|---|
| 6,1 | 33 | 1152 ×5 ($1.06w^2$) | 1152 ×5 | 1629, 814, 1629, 1629, 2304 |
| 6,2 | 33 | 1152 ×5 | 4608, 2304, 3258, 6516, 4608 | — |
| 8,1 | 61 | 4096 ×5 ($1.10w^2$) | 4096 ×5 | 5792, 5792, 5792, 11585, 5792 |
| 8,2 | 61 | 4096, 4096, 8192, 4096, 8192 | none on the grid ($\le T\cdot2^{11}$), 32768, 8192, 131072, none | — |

At $k=2$ the gap between $P^*$ and $P_{\rm all}$ is the mark class above (Part 2 logs only `mark!=T` counts, not the $dq$ breakdown, which is in Part 1), with one exception: $L=6$, seed 3, $P=1629$ is rejected by 40 **region** pairs plus 1 wheel-two-positions pair (max region load 40 against $T=36$), a cross-pool coincidence of the kind P6e saw with random positions. The trails in the log (`trail P:bad`) show the bad count does not decrease with $P$.

## What is not done

- $P^*=O(w^2)$ at $k=1$ is shown only for these sizes and this construction; at $k=2$ the binding mark class is explained but not removed, so nothing here gives $P=O(T)$ or closes P6.
- No claim about $M$ asymptotics: at these sizes $M$ is dominated by the record region.

## Reproducing

`python3 -IB density4_sidon.py > density4_sidon.log` (assertions on; `part1`, `part2`, `row L k` run one part). Per-row times go to stderr, so the log is deterministic. **Runtime: 9 min 38 s wall on one core, peak RSS 417 MB** (one row, `row 6 1`: 1.76 s wall, peak RSS 32604 KiB; Part 1 5 min 40 s, of which $L=8,k=2$ 157 s and $L=10,k=2$ 164 s; Part 2 ≈ 4 min). Log sha256 `21ade7c5f5522101…`; Part 1 was byte-identical to an earlier independent run of the same rows. The script edits no existing script or log; DENSITY4_WHEEL.md gets one pointer line.
