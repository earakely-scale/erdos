# A C scan of one Bose–Chowla q at the active row (REACHDENSE3 §4 item 1)

**Outcome: (b), restricted to images through $y_1,y_3$: at $q=388961$ no Bose image $cB+v$ ($c$ a unit) that contains $y_1$ and $y_3$ holds a fourth mark; the maximum is exactly 3 marks [exact computation]. Images avoiding $y_1$ or $y_3$ were not scanned, so a 4-mark Bose image at this $q$ is not excluded.** Follows [REACHDENSE3](REACHDENSE3.md) §1 (families, criterion, lifting) and §4 item 1. Code: [bosescan.c](bosescan.c) (C99 + stdlib), driver [run_bosescan.sh](run_bosescan.sh), verifier [verify_bose.py](verify_bose.py), log [bosescan.log](bosescan.log).

Notation is REACHDENSE2/3's: active $k=3$ row, $m=\ell^4=456976$, $M=\ell^8$, $\lceil4m/5\rceil=365581$, $|X|=161$, marks
$y_0,\dots,y_7=1,\ 120,\ 17402255676,\ 17402255677,\ 34804511099,\ 52206766487,\ 87011277249,\ 104413532642$.

## 1. Choice of $q$ and family [exact computation]

Bose–Chowla, not Singer: logs are needed only in $\mathbb F_{q^2}^*$, and Pohlig–Hellman is instant when $N=q^2-1$ is smooth. Among the 7,035 admissible Bose primes of REACHDENSE3 §3 (prime $q\ge\lceil4m/5\rceil+|X|$, $q^2-1\le M$), the one with the smallest largest prime factor of $q^2-1$ is
$$q=388961,\qquad N=q^2-1=151290659520=2^6\,3^4\,5\,7^4\,11\cdot13\cdot17 .$$
Every mark is $<N$, so marks are their own residues. $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$; $t$ is primitive (first such $(A,B)$ in lexicographic order; checked by $t^{N/p}\ne1$ for each $p\mid N$, in C and again in the verifier). $B=\{b\in\mathbb Z_N:t^b\in t+\mathbb F_q\}$ is computed by $q$ Pohlig–Hellman logs, each checked by re-exponentiation; the log prints $|B|=q$ and a hash of sorted $B$.

## 2. What is scanned [paper proof of coverage]

The scan fixes the mark pair $(y_1,y_3)$, whose difference $d=y_3-y_1$ is a unit mod $N$ (only $(1,3),(2,3),(6,7)$ are). For a unit $c$ and $v$, write $u=c^{-1}$. Then $y\in cB+v\iff u(y-v)\in B$. If the image contains $y_1$ and $y_3$, put $s=u(y_1-v)\in B$ and $s'=u(y_3-v)\in B$; then $u=(s'-s)d^{-1}$ and $v=y_1-cs$, so $(c,v)\mapsto(s,s')$ is injective, and conversely each ordered pair $s\ne s'$ of $B$ with $s'-s$ a unit gives one $(c,v)$. So the loop over all ordered pairs $(s,s')=(B[i],B[j])$, $i\ne j$, visits **every** $(c,v)$ whose image contains $y_1,y_3$, exactly once. Mark $y$ is then in the image iff $s+u(y-y_1)\in B$, i.e. $(s-sr_y)+s'r_y\in B$ with $r_y=(y-y_1)d^{-1}$; the code tabulates $B[j]r_y\bmod N$ so the inner loop is additions plus a filter/bisection lookup. Each pair with $\ge1$ extra hit is recounted exactly (no early exit) and kept only if $u$ is a unit. Slices are ranges of $i$, printed in chunks of 4096 values of $i$; the four slices $[0,98304)$, $[98304,196608)$, $[196608,294912)$, $[294912,388961)$ cover $0\le i<q$. Every chunk line reports its pair count $(q-1)\cdot\#i$ (all $j\ne i$); the log's 95 chunk lines are contiguous and their pair counts sum to $q(q-1)$, which the summary line checks.

Each distinct image is visited twice, since $B$ has the multiplier $q$ ($qB=B+\text{const}$, so $N\varphi(N)$ pairs $(c,v)$ give $N\varphi(N)/2$ images, REACHDENSE3 §1).

## 3. Result

[exact computation] The four slices ran to completion (on a loaded host, in two runs per slice; the second run of each slice restarted at the first $i$ its first run had not finished, and `bosescan.log` holds the two header lines, the chunk lines sorted by $i$, and a summary line summing them; a full rerun of `run_bosescan.sh` prints the same chunk lines, with per-slice totals in place of the summary). The 95 chunk lines cover $[0,388961)$ contiguously and their pair counts sum to $q(q-1)=151290270560$, so every ordered pair $(s,s')$, $s\ne s'$, of $B$ was visited (§2). Totals over all pairs:

| pairs $(s,s')$ | pairs with exactly 3 marks, third mark in $\{y_0,y_2,y_4,y_5,y_6\}$ (unit $u$) | pairs with $\ge4$ marks | max marks |
|---|---|---|---|
| 151290270560 | 351170 | 0 | 3 |

The 3-mark column is a partial count: the inner loop over the six other marks $y_0,y_2,y_4,y_5,y_6,y_7$ stops at the fifth miss, so a pair whose only extra hit is $y_7$ is not counted. This early exit does not affect the $\ge4$ column or the maximum: a fourth mark needs $\ge2$ hits among six, hence $\le4$ misses, and such a pair always reaches the exact recount.

So **no** $(c,v)$ with $c$ a unit and $\{y_1,y_3\}\subset cB+v$ has a fourth mark; no WITNESS line was printed, so the verifier and §3.3's one-mark repair had nothing to run on. Each image is visited twice (multiplier $q$), so the 3-mark pairs are 175585 distinct 3-mark images through $y_1,y_3$.

## 4. Heuristic comparison [heuristic]

In REACHDENSE3's random-mark model, the expected number of pairs $(c,v)$ whose image holds $y_1,y_3$ and $j$ given further marks is $N\varphi(N)(q/N)^{2+j}$ up to $1+O(1/q)$. With $\varphi(N)/N=3072/17017\approx0.1805$ and $q^2/N=1.0000$: three marks (6 choices of the third) $\approx6q\cdot0.1805\approx4.21\times10^5$ pairs, of which the 5 choices the counter sees (§3) give $\approx3.51\times10^5$; four marks (15 choices) $\approx15\cdot0.1805\approx2.7$ pairs $(c,v)$, i.e. about $1.35$ distinct images. Observed: 351170 three-mark pairs (third mark $\ne y_7$) against $\approx3.51\times10^5$ predicted (ratio 1.000), and 0 four-mark pairs against $\approx2.7$ predicted. A Poisson count with mean 2.7 is 0 with probability $e^{-2.7}\approx0.067$, so this single $q$ is mild evidence against the model, not a refutation. The 3-mark agreement supports the model's per-mark rate at this $q$; whether 4-mark events are suppressed by structure (the mark differences share factors with $N$, e.g. $\gcd(y_6-y_1,N)=63$, $\gcd(y_5-y_2,N)=343$) is not decided by one $q$.

## 5. What stays open [open]

- **4-mark images at $q=388961$ avoiding $y_1$ or $y_3$.** A 4-subset of the 8 marks need not contain a unit-difference pair, so this scan does not settle (a)/(b) for the whole $q$. Fixing a non-unit pair $(y_a,y_b)$ with $g=\gcd(y_b-y_a,N)>1$ makes $(c,v)\mapsto(s,s')$ $g$-to-one and needs a different parametrisation (open).  *Follow-up in [REACHDENSE7](REACHDENSE7.md): 4-mark images exist at this $q$ (5 distinct, through $(2,3)$ and $(6,7)$, partial scans); `bosescan_g.c` handles non-unit pairs (validated, not run); the one-mark deletion repair fails on all of them.* [Update (P9ap): aggregated in [REACHDENSE14](REACHDENSE14.md): all seven pair scans are complete with max 4, so no Bose image at $q=388961$ holds $\ge5$ marks; there are exactly 9 distinct 4-mark images, and deletion repair fails on all of them.]
- **Other $q$, and Singer images.** The C code is specific to Bose ($\mathbb F_{q^2}$ logs). Scanning the pairs $(2,3)$ and $(6,7)$ at this $q$ reuses `bosescan.c` unchanged (pass `2 3` or `6 7`), at the same cost (about 105 core-minutes per pair; open, not run).
- The one-mark repair of REACHDENSE3 §3.3 and the ψ comparison still need a witness.

Run: `sh run_bosescan.sh` (builds with `gcc -O2 -std=c99`, four slices in parallel, ≈26 min wall on 4 idle cores; here ≈80 min over two runs on a host at load ≈9; rewrites `bosescan.log`). A reviewer slice: `gcc -O2 -std=c99 -o bosescan bosescan.c && ./bosescan 388961 1 3 I0 I1 1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642` reproduces the header lines and, for `I0 I1` equal to one of the logged slices, that slice's line (one slice ≈ 26 min on one core; any single chunk, e.g. `0 4096`, reproduces its chunk line in ≈ 70 s; `0 200` takes ≈ 8 s and is a smoke test). Verifier: `python3 -IB verify_bose.py 388961 1 19 C V [Bfile]` (≈ 30 s with the $B$ dump, which `./bosescan … 0 0 <marks> Bfile` writes). Nothing in Lean is touched.
