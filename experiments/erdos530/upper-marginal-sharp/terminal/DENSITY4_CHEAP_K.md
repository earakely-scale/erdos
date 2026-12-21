# How CHEAP wheel slots grow with the number of pools (Erdős #530, P6τ)

**[proved on paper]** At wheel count $w=33$, there are legal six-mark rulers for which CHEAP's largest slot divided by $S+w$ grows at least as $\log k$, for every position range $P\ge w$. Here $k$ is the number of pools and $S$ is the largest ruler span. On the same family the growth is exactly of order $\log k$ when $P>31(k-1)(w-1)$. For $33\le P\le96(k-1)$ the growth on that same family is $\Theta(k\log k)$. The first factor of $\log k$ comes from the distinct prime cofactors. The extra factor of $k$ at small $P$ comes from the common multiplier.

## Bounds for the implemented rule [proved on paper]

Let $k,w\ge2$ and $P\ge w$. Each six-mark ruler starts at zero, has 15 distinct positive differences, and shares none with any other ruler. Define $m_c$ as the largest, over pools, of the number of **signed** ruler differences divisible by $c$, including zero. Write $c_0$ for the least separating multiplier ($m_{c_0}=1$), $c$ for the multiplier CHEAP actually chooses, and $s_*$ for its largest slot. For integer $b\ge2$ put $Q_k(b)=p_{\pi(b-1)+k}$, the $k$th prime at least $b$.

For every allowed $P$,
$$
 \max\{2S+1,\;c Q_k(w)\}\ \le s_*\ \le
 c_0 Q_k\!\left(\max\{2w,\lceil(2S+1)/c_0\rceil\}\right). \tag{1}
$$
Every candidate uses $k$ distinct primes at least $w$ and enforces the spacing $2S+1$ on every slot. For the upper bound, consider the separating candidate on either pass of the algorithm. Its prime floor is $w$ on the first pass and $2w$ on the retry. The algorithm tests $c_0$ on both passes and minimizes the largest slot over the candidates on the chosen pass. Even if the retry needs consecutive positions, they are distinct modulo every foreign prime because those primes are at least $w$. With the labels already distinct modulo $c_0$, all $6w$ sites are then distinct modulo the foreign slot. This proves (1) including the fallback. [CHEAP rule and residue test](DENSITY4_CHEAP.md)

Put $A=31(k-1)(w-1)$. When $P>A$ there is the additional bound
$$
 s_*\le Q_k(B),\qquad
 B=\max\{w,2S+1,\lceil P/q\rceil\},\quad q=\lfloor(P-1)/A\rfloor. \tag{2}
$$
Indeed $m_1=31$. At each step at most $A$ foreign residue classes are excluded, each containing at most $\lceil P/B\rceil\le q$ candidate positions. Since $Aq<P$, this $c=1$ candidate can always extend its partial position set. It participates in both comparisons. Also $P\le(q+1)A$ gives $B\le\max(w,2S+1,2A)$.

For an upper bound using **only** $k,S,w,P$, let
$$
 C=\min\{S+1,\;1+\max(5,\lceil30k\log_2 S\rceil)\}.
$$
The first term bounds $c_0$ since $S+1$ divides no positive difference. For $n=c_0-1$, every integer from 1 through $n$ divides one of the $15k$ positive differences, so their least common multiple divides the product of these differences, at most $S^{15k}$. Each binomial coefficient $\binom ni$ divides that lcm because Legendre's factorial formula contributes at most one for each prime power $p^a\le n$ to the $p$-valuation. Hence $2^n/(n+1)\le S^{15k}$, and $2^{n/2}\le 2^n/(n+1)$ for $n\ge6$. Thus $c_0\le C$. Successive applications of Bertrand's postulate give $Q_k(b)\le2^k b$. Using $c_0\lceil(2S+1)/c_0\rceil\le2S+c_0$ in (1) yields
$$
 s_*\le 2^k\max(2wC,\,2S+C).
$$
One can also remove the exponential dependence from this upper estimate. Put $N=\max(2w,2S+1)+k$ and $F(x)=\ln x+\ln\ln x$. For $b=\max(2w,\lceil(2S+1)/c_0\rceil)$ we have $6\le b+k\le N$ and $Q_k(b)\le p_{b+k}<(b+k)F(b+k)$ by the prime bound cited below. Hence for all $P\ge w$,
$$
 s_* < \big[\max(2wC,2S+C)+kC\big]F(N).
$$
Both parameter-only bounds apply simultaneously, together with (2) when $P>A$.

## A family that forces growth [proved on paper]

Use the greedy disjoint-difference rulers of [DENSITY4_PROOF, Lemma 1](DENSITY4_PROOF.md). For every $k\ge2$ they satisfy $15k\le S\le150k-34$. Fix $w=33$. There are eleven primes below 33, so (1) gives, on **every** pass and for **every** $P\ge33$,
$$
 \frac{s_*}{S+33}\ \ge\ \frac{p_{k+11}}{150k-1} \ >\ \frac{(k+11)\ln(k+11)}{150k-1}.
$$
This rules out a constant $C'$ independent of $k$ in $s_*\le C'(S+w)$ for this rule. For the matching upper bound at $P>992(k-1)$, (2) gives $B\le1984k$ and $\pi(B-1)+k\le1985k$. Therefore
$$
 \frac{s_*}{S+33}<
 \frac{1985k\big(\ln(1985k)+\ln\ln(1985k)\big)}{15k+33}.
$$
Here we use $p_n>n\ln n$ for $n\ge1$ and $p_n<n(\ln n+\ln\ln n)$ for $n\ge6$, the explicit Rosser–Schoenfeld inequalities also used for the STEPS layout. The two estimates give $\Theta(\log k)$ on this family in the stated large-$P$ regime. [Prime estimates and earlier STEPS comparison](DENSITY4_HOSTM.md)

**Small $P$ at the same $w=33$.** The greedy construction also gives a lower bound on the separating multiplier. After $j$ rulers, their positive differences contain every integer from 1 to $j$. Suppose the integers $1,\ldots,j-1$ are already covered. If $j$ is missing, it is the least missing positive difference. Starting the next ruler at $\{0\}$, the greedy algorithm then adds $j$ as its second mark, so $j-0$ is covered. If $j$ was already present it remains covered. The empty initial collection starts the induction at $j=1$. Consequently every $d\le k$ is itself a ruler difference and $c_0\ge k+1$.

For $33\le P\le96(k-1)$, every nonseparating candidate has $m_c\ge3$ (zero and both signs). Thus $(k-1)(w-1)m_c\ge P$, and CHEAP discards it. On both passes the rule uses $c=c_0$. In (1), $c_0\le S+1\le150k-33$ and $\lceil(2S+1)/c_0\rceil\le300$ since $c_0\ge k+1$. Hence
$$
 \frac{(k+1)p_{k+11}}{150k-1}
 \ \le\ \frac{s_*}{S+33}
 \ \le\ \frac{(150k-33)p_{k+300}}{15k+33}.
$$
The same prime estimates give $\Theta(k\log k)$ throughout this regime. In particular a fixed range $P=9216$ enters it at $k=97$. The random-ruler rows below are separate finite instances. These asymptotic statements concern the specified greedy family.

**Small $P$ and variable $w$.** Even at $k=2$ this particular rule admits no bound $C_2(S+w)$ over all $P\ge w$ and all $S,w$. Start with any two legal rulers and multiply every mark by $N=\operatorname{lcm}(1,\ldots,d)$ for any $d\ge2$. Scaling preserves difference disjointness. Let $S$ be the new largest span and take $P=w=S$. Every $c\le d$ divides a positive difference, so $c_0>d$. For any nonseparating $c$, $m_c\ge3$ and $(w-1)m_c\ge w=P$, so the algorithm discards that candidate. Its chosen multiplier must therefore be $c_0$, and $s_*\ge c_0 w$ gives $s_* /(S+w)\ge(d+1)/2$. The existence of other integer-slot rules with a uniform linear bound remains open.

## Fixed-range comparison [exact computation]

Both methods use $L=6$, the ordinary table, seed 1, and RANDOM's first accepted $(h,P)$ for that $k$. For the rows below $h=3$, $w=33$, $T=36$ and $V=216$. CHEAP regenerates the same rulers and record regions, applies its general slot and position rule, then checks the residues of all $6w$ sites modulo every foreign slot. A second check uses HDIST's difference decomposition on all $k\binom{6w}{2}$ within-pool wheel pairs. RANDOM and CHEAP each face the original fixed-candidate initial test and lex gate. A passing host is replayed in the original seven orders. The slot and host sizes are exact integers, and decimal ratios are rounded. [CHEAP](density4_cheap.py), [RANDOM](density4_random.py), [HDIST](density4_hdist.py)

| $k$ | $P$ | $S$ | $c=c_0$ | $m_c$ | Lower $\le s_*\le$ upper from (1)–(2) | $s_* /(S+w)$ | Pairs with $h_6=0$ / checked |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 4,608 | 54 | 21 | 1 | $861\le861\le1{,}163$ | $287/29\approx9.896552$ | 39,006 / 39,006 |
| 4 | 9,216 | 197 | 29 | 1 | $1{,}363\le1{,}363\le2{,}291$ | $1{,}363/230\approx5.926087$ | 78,012 / 78,012 |
| 8 | 9,216 | 310 | 74 | 1 | $4{,}958\le7{,}474\le7{,}474$ | $7{,}474/343\approx21.790087$ | 156,024 / 156,024 |

| $k$ | $t=kw$ | CHEAP occupied $M$ | CHEAP $t/(MV)^{1/3}$ | CHEAP replay | RANDOM occupied $M$ | RANDOM $t/(MV)^{1/3}$ |
|---:|---:|---:|---:|---|---:|---:|
| 2 | 66 | 90,069,579 | 0.024540 | Passed all 7 orders | 18,574,243 | 0.041536 |
| 4 | 132 | 1,828,681,298 | 0.017991 | Rejected at initial loads | 657,487,718 | 0.025300 |
| 8 | 264 | 44,710,343,783 | 0.012397 | Passed all 7 orders | 4,899,354,323 | 0.025906 |

All three RANDOM hosts passed all seven orders. For $k=4$, five offending pairs have load 36 and ten have load 37. Its listed CHEAP ratio describes the geometry of the rejected host. The earlier general-rule four-pool replay passed at $P=4608$, using different rulers and positions. At $k=2,4$ the lower bound in (1) is attained with the selected $c$. At $k=8$ the upper bound is attained. The changing span, multiplier, and prime floor account for the nonmonotone normalized sizes in these small random draws. [Earlier CHEAP replays](DENSITY4_CHEAP.md)

**Runtime cutoff.** RANDOM has no archived ordinary-table row at $k=16$ or $32$. The first timed run was the original seed-1 RANDOM search at $k=16$. At $h=3$ its initial test rejected $P=576,1152,2304,4608,9216,18432$, with 3,783, 1,011, 682, 306, 228 and 98 offending pairs respectively. The 900-second limit expired during the next candidate, before RANDOM returned an accepted $P$. Thus $k=8$ is the largest completed fixed-range comparison. The $k=32$ run was skipped under the task's stopping rule.

## Relation to the extremal problem

**[proved on paper, literature]** For the largest Sidon subset guaranteed in every $n$-point set, Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ found in the offline collection. Park also proves that coefficient. Phal–Gemini give an upper coefficient $1-2^{-1{,}050{,}004}$. The estimates here concern slot size within one terminal-graph construction. The literature comparison uses the available offline papers. [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/main/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338), [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984)

## Reproduction

From this directory, rerun the complete fixed-range rows and compare stdout byte for byte.

```sh
python3 -IB density4_cheap_k.py > /tmp/density4_cheap_k.out
cmp /tmp/density4_cheap_k.out density4_cheap_k.log
```

The script uses only the Python standard library and the repository's existing modules. It reads the archived RANDOM choices, regenerates the baseline hosts and checks their $M$, $t$ and published ratios. RANDOM's own timers remain on stderr. Two full runs on the shared host took 124.99 s and 138.66 s, peaking at 202,096 KiB and 202,240 KiB RSS, respectively. [Driver](density4_cheap_k.py), [deterministic stdout](density4_cheap_k.log), [original RANDOM log](density4_random.log)

The separate resource pilot was `timeout 15m python3 -IBu density4_random.py 6 ordinary 16 1`. GNU time recorded 900.02 s, peak RSS 581,292 KiB and exit 124. Its last completed range can vary with machine speed. The six completed rejection counts above are deterministic.
