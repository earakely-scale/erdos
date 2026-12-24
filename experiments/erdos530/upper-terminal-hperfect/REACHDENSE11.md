# 4-mark Bose scan of the non-unit pair (0,5) at q = 388961 (REACHDENSE8 §3, second non-unit pair)

Erdős #530, BOUND P9aj (t-9d164c7fce). Follow-up to [REACHDENSE7](REACHDENSE7.md) §1/§2/§5/§6, [REACHDENSE8](REACHDENSE8.md) §3 and [REACHDENSE10](REACHDENSE10.md). Labels: **[exact computation]**, **[open]**.

**Outcome: the 4-mark Bose scan of the non-unit pair $(0,5)$ is complete. Its 95 chunks cover every row $i\in[0,q)$, and `combine05.py` recounts every chunk's pair count independently from $B$ [exact computation]. No image holds $\ge5$ marks. Exactly 4 WITNESS lines have 4 marks. All of them have marks $\{y_0,y_3,y_5,y_6\}$, and they give **2 NEW distinct 4-mark images**. Full residue-set comparison shows they differ from every image found before (REACHDENSE7–10). This is forced anyway: neither image contains a pair that earlier scans covered, namely $(1,3),(2,3),(6,7),(0,4)$. `bose_repair.py` shows that deletion repair cannot add a 5th mark to either image. For every missing mark, the packing lower bound (70494–78436) exceeds the slack 23380 [exact computation]. So REACHDENSE7 §5's conclusion also covers every 4-mark image of $(0,5)$.**

Setting and marks are those of REACHDENSE5/7, unchanged: $q=388961$, $N=q^2-1$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, $B=\{b:t^b\in t+\mathbb F_q\}$, marks $y_0..y_7=$ `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`. Pair $(0,5)$ has $d=y_5-y_0=52206766486$ and $g=\gcd(d,N)=98$. The scanner is REACHDENSE7's [bosescan_g.c](bosescan_g.c), unchanged. It enumerates every same-residue ordered pair $(s,s')$ of $B$ mod $g$ and all $g$ lifts $u$ (REACHDENSE7 §2), so it visits every unit $(c,v)$ whose image holds $y_0$ and $y_5$.

Files: `bosescan_05_p11_<I0>.log` (one log per slice run, table in §1); [combine05.py](combine05.py) / [combine05.log](combine05.log), which is REACHDENSE10's `combine04.py` with $G=98$; [images05.log](images05.log), from REACHDENSE9's [images67.py](images67.py), unchanged; [verify05.log](verify05.log); [bose_repair05.log](bose_repair05.log).

## 1. Coverage [exact computation]

Each slice ran `./bosescan_g 388961 0 5 I0 I1 <marks>`, with one log per run. The first four runs covered $[0,98304)$, $[98304,196608)$, $[196608,294912)$ and $[294912,388961)$ until `timeout`. Every later run resumed its slice at the end of the last completed 4096-row chunk. Lines after a run's last chunk line belong to an unfinished chunk, and the next run redoes that chunk.

| log | start $I_0$ | chunks | rows covered |
|---|---|---|---|
| bosescan_05_p11_0.log | 0 | 6 | [0,24576) |
| bosescan_05_p11_24576.log | 24576 | 6 | [24576,49152) |
| bosescan_05_p11_49152.log | 49152 | 5 | [49152,69632) |
| bosescan_05_p11_69632.log | 69632 | 5 | [69632,90112) |
| bosescan_05_p11_90112.log | 90112 | 2 | [90112,98304) |
| bosescan_05_p11_98304.log | 98304 | 6 | [98304,122880) |
| bosescan_05_p11_122880.log | 122880 | 6 | [122880,147456) |
| bosescan_05_p11_147456.log | 147456 | 5 | [147456,167936) |
| bosescan_05_p11_167936.log | 167936 | 5 | [167936,188416) |
| bosescan_05_p11_188416.log | 188416 | 2 | [188416,196608) |
| bosescan_05_p11_196608.log | 196608 | 5 | [196608,217088) |
| bosescan_05_p11_217088.log | 217088 | 6 | [217088,241664) |
| bosescan_05_p11_241664.log | 241664 | 5 | [241664,262144) |
| bosescan_05_p11_262144.log | 262144 | 5 | [262144,282624) |
| bosescan_05_p11_282624.log | 282624 | 3 | [282624,294912) |
| bosescan_05_p11_294912.log | 294912 | 6 | [294912,319488) |
| bosescan_05_p11_319488.log | 319488 | 6 | [319488,344064) |
| bosescan_05_p11_344064.log | 344064 | 5 | [344064,364544) |
| bosescan_05_p11_364544.log | 364544 | 5 | [364544,385024) |
| bosescan_05_p11_385024.log | 385024 | 1 | [385024,388961) |

`python3 -I combine05.py Bfile bosescan_05_p11_*.log` ([combine05.log](combine05.log)) checks four things:
- each chunk line's pair count against an independent recount from $B$, namely $\sum_{i\in\text{chunk}}(\#\{j: B_j\equiv B_i \bmod 98\}-1)$;
- that the summed count matches the header total 1543393280;
- that the chunk intervals are pairwise disjoint;
- that their union is exactly $[0,q)$.

Result ([combine05.log](combine05.log)): 95 chunks, union exactly $[0,388961)$, all recounts OK, summed pairs = header total. 342184 (pair, lift) images have 3 marks, 4 have 4 marks, and none has more (max 4).

## 2. Witnesses [exact computation]

Every WITNESS line of the pair, deduplicated by $(c,v)$:

| # | $c$ | $v$ | marks | log |
|---|---|---|---|---|
| 1 | 48869017019 | 40155972358 | 0 3 5 6 | bosescan_05_p11_319488.log |
| 2 | 58911964219 | 40155972358 | 0 3 5 6 | bosescan_05_p11_69632.log |
| 3 | 124514346779 | 115801302118 | 0 3 5 6 | bosescan_05_p11_319488.log |
| 4 | 134557293979 | 115801302118 | 0 3 5 6 | bosescan_05_p11_69632.log |

[images05.log](images05.log) runs `images67.py` on the known images first: #0–#4 are REACHDENSE10's `images04.log` list and #5 is REACHDENSE9's new image. The (0,5) witnesses follow, sorted by $c$. Lines #6 ($c=48869017019$) and #7 ($c=58911964219$) are **NEW**, with different hashes (`174b4f45a8f0e4f3`, `24cec5b5c803ebb5`). #8 ($c=124514346779$) is the same image as #7, and #9 ($c=134557293979$) is the same image as #6. As in REACHDENSE9, each image is found twice, once as $c$ and once as its Frobenius conjugate $qc \bmod N$ ($q\cdot48869017019\equiv134557293979$, $q\cdot124514346779\equiv58911964219$). So the scan finds 2 distinct new images.

[verify05.log](verify05.log) replays all four witness lines from scratch with `verify_bose.py`. It checks that $t$ is primitive and that Bfile is exactly the $q$ logs of $t+\mathbb F_q$. It also checks that each image holds exactly 4 marks, $[1, 17402255677, 52206766487, 87011277249]=\{y_0,y_3,y_5,y_6\}$.

**Repair** ([bose_repair05.log](bose_repair05.log), which holds `verify_bose.py` followed by `bose_repair.py` for each new image): neither image meets a core site. The deletion slack for one extra mark is $q+1-1-\lceil4m/5\rceil=23380$ ($0.0512m$). For each missing mark $y\in\{y_1,y_2,y_4,y_7\}$, the disjoint packing of conflicts is:
- 70494, 75720, 77980 and 78328 for the first image;
- 70787, 75727, 77948 and 78436 for the second.

Every one is larger than the slack. So **5 marks by deletion are impossible**, as for REACHDENSE7's images (§5).

## 3. Still open [open]

- The non-unit pairs $(1,2)$ and $(4,5)$ ($g=84$ and $252$; REACHDENSE7 §1), about 10 core-hours each. Pairs $(0,4)$ (REACHDENSE10) and $(0,5)$ (this note) are done, as are the unit pairs $(1,3)$ (REACHDENSE5), $(2,3)$ (REACHDENSE8) and $(6,7)$ (REACHDENSE9).
- So whether any Bose image at this $q$ holds $\ge5$ marks is still open, pending those two pairs. By REACHDENSE7 §1, an image with $\ge5$ marks contains a 4-subset that meets one of the seven pairs. [Update (P9ap): aggregated in [REACHDENSE14](REACHDENSE14.md): all seven pair scans are complete with max 4, so no Bose image at $q=388961$ holds $\ge5$ marks; there are exactly 9 distinct 4-mark images, and deletion repair fails on all of them.]

## Reproduce (from this folder)

```sh
gcc -O2 -std=c99 -o bosescan bosescan.c && gcc -O2 -std=c99 -o bosescan_g bosescan_g.c   # unchanged
Y="1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642"
./bosescan 388961 1 3 0 0 $Y Bfile                 # dump B (≈ 7 s)
./bosescan_g 388961 0 5 0 4096 $Y | head -5 | cmp - <(head -5 bosescan_05_p11_0.log)   # one chunk (≈ 5–12 min)
python3 -I combine05.py Bfile bosescan_05_p11_*.log | cmp - combine05.log
python3 -I images67.py Bfile 71223066263 108613497350 138469713937 47994339049 16776851393 26100155733 924726107 28213288494 24584372473 4733980929 124456402471 8464905982 48869017019 40155972358 58911964219 40155972358 124514346779 115801302118 134557293979 115801302118 | cmp - images05.log
(for cv in "48869017019 40155972358" "58911964219 40155972358" "124514346779 115801302118" "134557293979 115801302118"; do python3 -IB verify_bose.py 388961 1 19 $cv Bfile; done) | cmp - verify05.log
(for cv in "48869017019 40155972358" "124514346779 115801302118"; do echo "## verify c=${cv% *} v=${cv#* }"; python3 -IB verify_bose.py 388961 1 19 $cv Bfile; echo "## repair c=${cv% *} v=${cv#* }"; python3 -B bose_repair.py 388961 1 19 $cv Bfile; done) | cmp - bose_repair05.log   # ≈ 3 min
```

Nothing in Lean is touched.
