# 4-mark Bose images at q = 388961, and why one more mark by deletion fails (REACHDENSE5 §5)

**Outcome: (a). At $q=388961$ there are Bose–Chowla images $cB+v$ that hold 4 of the 8 marks [exact computation]: 6 WITNESS lines, which are 5 distinct images, each replayed by `verify_bose.py`. The REACHDENSE3 §4 item 3 one-mark deletion repair fails on every one of them [exact computation]: adding any 5th mark forces at least 70551 deletions ($0.154m$), while the slack is 23380 ($0.051m$).** The scans of the unit pairs $(2,3)$ and $(6,7)$ are partial (25–27 % of rows, §3). The non-unit pairs are parametrised and validated, but not run (§2, §5). Scope as agreed with the task creator in the task thread: the witnesses, the repair attempt, the partial coverage stated exactly, and non-unit pairs left [open] with their cost.

Files: [bosescan_g.c](bosescan_g.c) (non-unit pair scanner), [brute_test.py](brute_test.py) / [brute_test.log](brute_test.log) (small-$q$ cross-check), [cover_check.py](cover_check.py) / [cover_check.log](cover_check.log), [bosescan_23.log](bosescan_23.log), [bosescan_67.log](bosescan_67.log), [verify_witnesses.log](verify_witnesses.log), [bose_repair.py](bose_repair.py) / [bose_repair.log](bose_repair.log). Setting and notation follow [REACHDENSE5](REACHDENSE5.md): $q=388961$, $N=q^2-1$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, $B=\{b:t^b\in t+\mathbb F_q\}$, active row $m=26^4=456976$, $\lceil4m/5\rceil=365581$, $|X|=161$, marks $y_0..y_7=$ `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`.

## 1. Which mark pairs need scanning [exact computation]

`cover_check.py` computes $\gcd(y_b-y_a,N)$ for all 28 pairs. Only $(1,3),(2,3),(6,7)$ give units. An image with $\ge4$ marks contains some 4-subset. There are 32 four-subsets that contain no unit pair. No set of $\le3$ non-unit pairs meets all 32 (exhaustive). Exactly four 4-pair sets do, among them $\{(0,4),(0,5),(1,2),(4,5)\}$ with $g=14,98,84,252$. So a complete answer at this $q$ means scanning $(1,3)$ (done in REACHDENSE5), $(2,3)$, $(6,7)$ and these four non-unit pairs.

## 2. Non-unit pairs: parametrisation [paper proof] and validation [exact computation]

Fix $a\ne b$, $d=y_b-y_a$, $g=\gcd(d,N)$. Suppose $cB+v$ ($c$ a unit, $u=c^{-1}$) contains $y_a$ and $y_b$. Put $s=u(y_a-v)$ and $s'=u(y_b-v)$. Then $s,s'\in B$, $s\ne s'$, and $ud\equiv s'-s\pmod N$, so $s\equiv s'\pmod g$. Conversely, for each such ordered pair, $ud\equiv s'-s$ has exactly $g$ solutions $u=wD+\ell N/g$ ($w=(s'-s)/g$, $D=(d/g)^{-1}\bmod N/g$, $0\le\ell<g$). Each unit solution gives $c=u^{-1}$ and $v=y_a-cs$, and mark $y_k$ is in the image iff $s+u(y_k-y_a)\in B$. Every $(c,v)$ with $y_a,y_b$ in its image arises from exactly one $(s,s',\ell)$, so enumerating every same-residue ordered pair and all $g$ lifts visits each such $(c,v)$ exactly once. Non-unit lifts are discarded. `bosescan_g.c` is `bosescan.c` with this loop, and each hit re-derives $u$ and asserts $ud\equiv s'-s$. For $g=1$ it is the REACHDENSE5 scan.

*Validation.* `brute_test.py q seed` takes 8 random marks in $\mathbb Z_N$ and, for **all 28 pairs**, compares the WITNESS set $\{(c,v)\}$ of `bosescan_g` with a brute-force enumeration of every unit $c$ and every $v$. The sets are identical at $q=31$ (seed 1) and $q=29$ (seed 7), with $g$ from 1 to 105 ([brute_test.log](brute_test.log), 56 lines `OK`). Also, at $q=388961$, on rows $[0,64)$ of the pairs $(1,3),(2,3),(6,7)$, `bosescan_g` prints the same counts as `bosescan`.

## 3. Unit pairs (2,3) and (6,7): partial scans [exact computation]

`bosescan.c` was run unchanged (`./bosescan 388961 2 3 I0 I1 <marks>`, and the same with `6 7`), in two slices per pair, on a loaded host. The turn ended before the slices finished. The combined logs list the completed 4096-row chunk lines sorted by $i$, then a SUMMARY line checked by script (contiguous ranges, and each chunk's pair count $=(q-1)\cdot$rows):

| pair | rows $i$ covered (of $q$) | ordered pairs $(s,s')$ | 3-mark pairs* | $\ge4$-mark pairs | max |
|---|---|---:|---:|---:|---:|
| (2,3) | $[0,49152)\cup[196608,245760)$ = 98304 (25.3 %) | 38236323840 | 89151 | 3 | 4 |
| (6,7) | $[0,53248)\cup[196608,249856)$ = 106496 (27.4 %) | 41422684160 | 96068 | 2 | 4 |

\*Partial count, with the early exit explained in REACHDENSE5 §3. A fourth WITNESS line for $(2,3)$ was printed inside the unfinished chunk $[49152,53248)$. It is listed in the log but not counted in the table.

## 4. The witnesses [exact computation]

All six WITNESS lines were replayed with `python3 -IB verify_bose.py 388961 1 19 c v Bfile` ([verify_witnesses.log](verify_witnesses.log)). Each run checks from scratch that $t$ is primitive, that the Bfile is exactly the $q$ logs of $t+\mathbb F_q$, and that the image holds **exactly 4** marks:

| # | $c$ | $v$ | marks (indices) |
|---|---|---|---|
| 1 | 71223066263 | 108613497350 | 2 3 4 5 |
| 2 | 138469713937 | 47994339049 | 2 3 4 5 |
| 3 | 146194848497 | 123639668809 | 2 3 4 5 (same image as #2: $c_3=q\,c_2$, the multiplier of REACHDENSE5 §2) |
| 4 | 16776851393 | 26100155733 | 0 1 6 7 |
| 5 | 924726107 | 28213288494 | 2 5 6 7 |
| 6 | 24584372473 | 4733980929 | 0 2 3 4 (from the unfinished chunk) |

That gives 5 distinct images, checked by comparing the full residue sets. Each image has $q=388961\ge\lceil4m/5\rceil+|X|$ elements, and its identity lift into $[1,N]\subseteq[1,M]$ is Sidon in $\mathbb Z$ (REACHDENSE3 §1). None of the 5 images meets a core site of $X$ (§5 log, "core-site hits 0"). **So each image is a dense Sidon set with 4 marks and no repair** (density $q/m=0.851$). That is one mark more than any Ruzsa image reached (REACHDENSE2/4).

[heuristic] REACHDENSE5 §4's random-mark model predicts $\approx2.7$ four-mark pairs $(c,v)$ per full unit-pair scan, so $\approx0.7$ for each partial scan here. Observed: 3 (+1) and 2, after 0 for $(1,3)$. Three of the five images hold $\{y_2,y_3,y_4,y_5\}$. These marks are nearly an arithmetic progression ($y_3=y_2+1$, $y_4\approx2y_2$, $y_5\approx3y_2$), which may explain the excess. This is not tested further.

## 5. One-mark repair (REACHDENSE3 §4 item 3) [exact computation]: fails

`bose_repair.py q A B c v Bfile` takes the lifted image $I$ ($|I|=q$) and, for each mark $y\notin I$, lists **every** Sidon conflict created by adding $y$: $y+s=s_1+s_2$ ($s,s_1,s_2\in I$, $s_1=s_2$ allowed) and $2y=s_1+s_2$. With $t^{u(x-v)}=t+\beta(x)$ and $Z=t^{u(y-v)}$, the first condition mod $N$ reads $Z(t+\beta(s))=(t+\beta(s_1))(t+\beta(s_2))$, a quadratic whose sum and product are linear in $\beta(s)$. It is solved for all $s$ at once with a square-root table, and each solution is kept only if the equation holds in $\mathbb Z$. A direct $O(q)$ search for 40 sampled $s$ per $y$ is asserted to find no conflict outside the list. One non-mark element of each conflict must be deleted. The script reports a pairwise-disjoint packing of conflicts, which is a lower bound on the deletions any deletion-only repair needs, and a greedy hitting set, which is an upper bound. The slack is $|I|+1-\lceil4m/5\rceil-(\text{core-site hits})=23380=0.0512m$.

Over all 6 witnesses × 4 candidate fifth marks (24 runs, [bose_repair.log](bose_repair.log)):

| | min | max |
|---|---:|---:|
| conflicts | 97061 | 145042 |
| disjoint packing (lower bound) | 70551 ($0.1544m$) | 78692 ($0.1722m$) |
| greedy deletions | 73210 | 95457 |

**In all 24 runs the packing exceeds the slack by a factor $\ge3.0$. No deletion-only repair of these images reaches 5 marks at size $\ge\lceil4m/5\rceil$.** Best greedy result: $|I|=315752=0.691m$. This fits REACHDENSE2's estimate of about $0.19m$ per extra mark from a perfect-size set. The heuristic of REACHDENSE3 §4 item 3 assumed a start at size $\ge0.99m$. Here the start is only $q/m=0.851$, so the slack is too small. Witnesses #2 and #3 are the same image: their conflict counts agree exactly, and their packings differ by up to 24 because the greedy packing order follows set iteration.

## 6. What stays open [open]

- **Completing $(2,3)$ and $(6,7)$ at this $q$.** [Update (P9ae): $(2,3)$ is complete in [REACHDENSE8](REACHDENSE8.md): all rows, max 4 marks, no new image.] [Update (P9af): $(6,7)$ is complete in [REACHDENSE9](REACHDENSE9.md): all rows, max 4 marks, one new 4-mark image (marks 3 4 6 7), deletion repair impossible.] The remaining 74.7 % / 72.6 % of rows take about 6 core-hours per pair. The measured rate was 3–4 min per 4096-row chunk per core at load ≈ 9. Resume each slice from the last chunk end in the logs.
- **The non-unit pairs $(0,4),(0,5),(1,2),(4,5)$** with `bosescan_g` (`./bosescan_g 388961 a b I0 I1 <marks>`). Each has $\approx q^2/g$ same-residue pairs times $g$ lifts, so $\approx q^2$ work. The measured rate on $(0,4)$ was 64 rows in 6 s under load, so ≈ 10 core-hours per pair. Not run.
  - [Update (P9ah): $(0,4)$ is complete in [REACHDENSE10](REACHDENSE10.md): max 4 marks, and its only 4-mark image is one already known.]
- **5-mark images.** By REACHDENSE3 §3 the expectation is $\approx0.13$ for the whole row (7,035 primes), $\approx2\times10^{-5}$ per $q$, so finishing this one $q$ is unlikely to produce one. Since repair by deletion fails (§5), a 5-mark witness needs either a 5-mark image or a repair beyond deletion: re-lifting, which REACHDENSE4 measured for Ruzsa images, or Singer images with $q\ge0.99m$, as REACHDENSE3 §4 item 3 proposed. That route needs $\mathbb F_{q^3}$ logs and is not attempted here. [Update (P9ap): aggregated in [REACHDENSE14](REACHDENSE14.md): all seven pair scans are complete with max 4, so no Bose image at $q=388961$ holds $\ge5$ marks; there are exactly 9 distinct 4-mark images, and deletion repair fails on all of them.]

Run (from this folder): `gcc -O2 -std=c99 -o bosescan_g bosescan_g.c && python3 -I brute_test.py 31 1` (≈ 1 min; writes `Bq.txt`); `python3 -I cover_check.py` (≈ 1 s); `./bosescan 388961 1 3 0 0 <marks> Bfile` to dump $B$, then `python3 -IB verify_bose.py 388961 1 19 c v Bfile` per witness (≈ 30 s) and `python3 -B bose_repair.py 388961 1 19 c v Bfile` per witness (≈ 25 s). Nothing in Lean is touched.
