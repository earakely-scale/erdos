# 4-mark Bose scan of the non-unit pair (0,4) at q = 388961 (REACHDENSE8 §3, first non-unit pair)

Erdős #530, BOUND P9ah (t-1ce67c3ff1). Follow-up to [REACHDENSE7](REACHDENSE7.md) §1/§2/§6 and [REACHDENSE8](REACHDENSE8.md) §3. Labels: **[exact computation]**, **[open]**.

**Outcome: the 4-mark Bose scan of the non-unit pair $(0,4)$ is complete. Its 95 chunks cover every row $i\in[0,q)$, and every chunk's pair count is recounted independently from $B$ (`combine04.py`) [exact computation]. No image holds $\ge5$ marks. Exactly 2 WITNESS lines have 4 marks, both with marks $0,2,3,4$, and they are one single image: the image #4 of REACHDENSE8's `images23.log`, already found by the $(2,3)$ scan, checked by full residue-set comparison [exact computation]. So $(0,4)$ gives no new 4-mark image, and REACHDENSE7 §5's deletion-repair result already covers it.**

Setting and marks are those of REACHDENSE5/7, unchanged: $q=388961$, $N=q^2-1$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, $B=\{b:t^b\in t+\mathbb F_q\}$, marks $y_0..y_7=$ `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`. Pair $(0,4)$ has $d=y_4-y_0=34804511098$ and $g=\gcd(d,N)=14$. The scanner is REACHDENSE7's [bosescan_g.c](bosescan_g.c), unchanged. It enumerates every same-residue ordered pair $(s,s')$ of $B$ mod $g$ and all $g$ lifts $u$ (REACHDENSE7 §2), so it visits every unit $(c,v)$ whose image holds $y_0$ and $y_4$ exactly once.

Files: `bosescan_04_p10_<I0>.log` (one log per slice run, table in §1), [combine04.py](combine04.py) / [combine04.log](combine04.log), [images04.log](images04.log) (from REACHDENSE8's [images23.py](images23.py), unchanged), [verify04.log](verify04.log).

## 1. Coverage [exact computation]

Each slice ran `./bosescan_g 388961 0 4 I0 I1 <marks>` with one log per run. The first four runs covered $[0,98304)$, $[98304,196608)$, $[196608,294912)$, $[294912,388961)$ until `timeout`. Every later run resumed its slice at the end of the last completed 4096-row chunk. Lines after a run's last chunk line belong to an unfinished chunk, and the next run redoes that chunk.

| log | start row | completed chunks | covered rows |
|---|---|---|---|
| bosescan_04_p10_0.log | 0 | 8 | [0,32768) |
| bosescan_04_p10_32768.log | 32768 | 1 | [32768,36864) |
| bosescan_04_p10_36864.log | 36864 | 8 | [36864,69632) |
| bosescan_04_p10_69632.log | 69632 | 4 | [69632,86016) |
| bosescan_04_p10_86016.log | 86016 | 3 | [86016,98304) |
| bosescan_04_p10_98304.log | 98304 | 8 | [98304,131072) |
| bosescan_04_p10_131072.log | 131072 | 1 | [131072,135168) |
| bosescan_04_p10_135168.log | 135168 | 9 | [135168,172032) |
| bosescan_04_p10_172032.log | 172032 | 4 | [172032,188416) |
| bosescan_04_p10_188416.log | 188416 | 2 | [188416,196608) |
| bosescan_04_p10_196608.log | 196608 | 8 | [196608,229376) |
| bosescan_04_p10_229376.log | 229376 | 1 | [229376,233472) |
| bosescan_04_p10_233472.log | 233472 | 8 | [233472,266240) |
| bosescan_04_p10_266240.log | 266240 | 4 | [266240,282624) |
| bosescan_04_p10_282624.log | 282624 | 3 | [282624,294912) |
| bosescan_04_p10_294912.log | 294912 | 8 | [294912,327680) |
| bosescan_04_p10_327680.log | 327680 | 1 | [327680,331776) |
| bosescan_04_p10_331776.log | 331776 | 8 | [331776,364544) |
| bosescan_04_p10_364544.log | 364544 | 4 | [364544,380928) |
| bosescan_04_p10_380928.log | 380928 | 2 | [380928,388961) |

The four runs starting at 86016, 188416, 282624 and 380928 finished their slices.

`python3 -I combine04.py Bfile bosescan_04_p10_*.log` ([combine04.log](combine04.log)) checks the following:
- each chunk line's pair count against an independent recount from $B$, namely $\sum_{i\in\text{chunk}}(\#\{j: B_j\equiv B_i \bmod 14\}-1)$;
- that the header total $10806086720=\sum_r n_r(n_r-1)$ agrees (residue classes mod 14: $n_0=27782$, all others 27783);
- that the chunk intervals are pairwise disjoint;
- that their union is exactly $[0,q)$.

Result ([combine04.log](combine04.log)): 95 chunks, union exactly $[0,388961)$, all recounts OK, summed pairs $=10806086720=$ header total. 350,510 (pair, lift) images have 3 marks, 2 have 4 marks, and none has more (max 4).

## 2. Witnesses [exact computation]

Every WITNESS line of the pair, deduplicated by $(c,v)$:

| $c$ | $v$ | marks | log |
|---|---|---|---|
| 35966508953 | 80379310689 | 0 2 3 4 | bosescan_04_p10_36864.log (unfinished chunk) and bosescan_04_p10_69632.log (chunk $[69632,73728)$ redone) |
| 24584372473 | 4733980929 | 0 2 3 4 | bosescan_04_p10_380928.log |

[images04.log](images04.log) runs `images23.py` on the five distinct images #0–#4 of `images23.log`, followed by the two lines above (and #4 again as a control). Both lines give the same full residue set as #4 (`99fe2cdc1dac7fe1`), so they are **not new**. The first is $c\mapsto qc$ of the second (`images23.log` #6 lists it already). [verify04.log](verify04.log) replays both lines from scratch with `verify_bose.py`: $t$ is primitive, Bfile is exactly the $q$ logs of $t+\mathbb F_q$, and each image holds exactly 4 marks ($y_0,y_2,y_3,y_4$). No new image means `bose_repair.py` has nothing new to run on.

## 3. Still open [open]

- The non-unit pairs $(0,5),(1,2),(4,5)$ ($g=98,84,252$; REACHDENSE7 §1), about 10 core-hours each by the rate above. Pair $(0,4)$ is now done, as are the unit pairs $(1,3)$ (REACHDENSE5) and $(2,3)$ (REACHDENSE8). The unit pair $(6,7)$ is done in REACHDENSE9 (P9af, pending review at the time of writing).
- So whether any Bose image at this $q$ holds $\ge5$ marks is still open, pending those three pairs. By REACHDENSE7 §1, an image with $\ge5$ marks contains a 4-subset that meets one of the seven pairs. [Update (P9ap): aggregated in [REACHDENSE14](REACHDENSE14.md): all seven pair scans are complete with max 4, so no Bose image at $q=388961$ holds $\ge5$ marks; there are exactly 9 distinct 4-mark images, and deletion repair fails on all of them.]

## Reproduce (from this folder)

```sh
gcc -O2 -std=c99 -o bosescan bosescan.c && gcc -O2 -std=c99 -o bosescan_g bosescan_g.c   # unchanged
Y="1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642"
./bosescan 388961 1 3 0 0 $Y Bfile                 # dump B (≈ 7 s)
./bosescan_g 388961 0 4 0 4096 $Y                  | head -5 | cmp - <(head -5 bosescan_04_p10_0.log)   # one chunk (≈ 5–12 min); checked identical
python3 -I combine04.py Bfile bosescan_04_p10_*.log | cmp - combine04.log
python3 -I images23.py Bfile 71223066263 108613497350 138469713937 47994339049 16776851393 26100155733 924726107 28213288494 24584372473 4733980929 35966508953 80379310689 24584372473 4733980929 | cmp - images04.log
(python3 -IB verify_bose.py 388961 1 19 35966508953 80379310689 Bfile && python3 -IB verify_bose.py 388961 1 19 24584372473 4733980929 Bfile) | cmp - verify04.log   # ≈ 30 s
```

Nothing in Lean is touched.
