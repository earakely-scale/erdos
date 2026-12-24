# 4-mark Bose scan of the non-unit pair (1,2) at q = 388961 (REACHDENSE8 §3)

Erdős #530, BOUND P9ak (t-f9cf11788f). Follow-up to [REACHDENSE7](REACHDENSE7.md) §6 and [REACHDENSE8](REACHDENSE8.md) §3. This is the third non-unit pair, with $g=84$. Labels: **[exact computation]**, **[open]**.

**Outcome: the 4-mark Bose scan of the non-unit pair $(1,2)$ is complete. Its 95 chunk logs cover every row $i\in[0,q)$, and their pair counts sum to the scanner's same-residue total (`combine12.py`) [exact computation]. No image holds $\ge5$ marks (max 4). Exactly 2 WITNESS lines have 4 marks, both with marks $y_1,y_2,y_5,y_7$. Full residue-set comparison shows they are one single image, and that image is NEW: it is not among the five distinct images #0–#4 of REACHDENSE8's `images23.log` [exact computation]. `verify_bose.py` replays both lines from scratch with exactly 4 marks. `bose_repair.py` on the new image shows that no 5th mark can be added by deletion: for each of the 4 missing marks, the disjoint conflict packing is ≥ 70570 = 0.154 m, against a deletion slack of 23380 [exact computation].**

Setting and marks are those of REACHDENSE5/7, unchanged: $q=388961$, $N=q^2-1$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, $B=\{b:t^b\in t+\mathbb F_q\}$, marks $y_0..y_7=$ `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`. Pair $(1,2)$ has $d=y_2-y_1=17402255556$ and $g=\gcd(d,N)=84$. The scanner is REACHDENSE7's [bosescan_g.c](bosescan_g.c), unchanged. It enumerates every same-residue ordered pair $(s,s')$ of $B$ mod $g$ and all $g$ lifts $u$ (REACHDENSE7 §2). So it visits every unit $(c,v)$ whose image holds both $y_1$ and $y_2$. [verify_bose.py](verify_bose.py) and [bose_repair.py](bose_repair.py) are unchanged as well.

Files: `bosescan_12_<I0>.log` (95 logs, one 4096-row chunk each, $I_0=0,4096,\dots,385024$), [combine12.py](combine12.py) / [combine12.log](combine12.log), [images12.log](images12.log) (made by REACHDENSE8's [images23.py](images23.py), unchanged), [verify12.log](verify12.log), [repair12.log](repair12.log).

## 1. Coverage [exact computation]

Each chunk ran `./bosescan_g 388961 1 2 I0 I1 <marks>` with $I_1=\min(I_0+4096,q)$. Each run wrote to a temporary file, and the file was renamed to `bosescan_12_<I0>.log` only after the scanner printed its final `slice` line. Runs stopped by a turn's `timeout` left only temporary files. Those were deleted, and the chunk was rerun from its start. So every committed log is one complete, uninterrupted run.

`python3 -I combine12.py bosescan_12_*.log` ([combine12.log](combine12.log)) checks the following:
- every log has the same header ($q$, $|B|$ and its hash, pair, $g$, same-residue total);
- each log holds exactly one `chunk` line and one `slice` line, and they agree;
- the number of WITNESS lines in a log equals its ≥4 count;
- the chunks are pairwise disjoint and their union is $[0,q)$;
- the summed pair count equals the header's same-residue total.

| ordered pairs scanned | images with 3 marks | with ≥4 marks | max marks |
|---|---|---|---|
| 1800884800 | 348082 | 2 | 4 |

Each chunk costs about 80 s on one idle core. At host load ≈ 7–12 it took ≈ 7–12 min wall, so the whole scan took ≈ 2 core-hours of CPU over 6 turns.

## 2. Witnesses [exact computation]

| $c$ | $v$ | marks | chunk | image |
|---|---|---|---|---|
| 36192295189 | 63248520137 | $y_1,y_2,y_5,y_7$ | [20480,24576) | NEW, residue-set hash `77fa5dfe2394ff84` |
| 98041991669 | 138893849897 | $y_1,y_2,y_5,y_7$ | [221184,225280) | the same image as the row above |

[images12.log](images12.log) runs `images23.py` on the five distinct images #0–#4 of `images23.log`, followed by the two witnesses. The first witness's full residue set differs from all five. The second witness's residue set equals the first's. The image also differs from every image found by the $(6,7)$ scan ([REACHDENSE9](REACHDENSE9.md)) and the $(0,4)$ scan ([REACHDENSE10](REACHDENSE10.md)), because `verify_bose.py` shows it holds exactly the marks $y_1,y_2,y_5,y_7$, so it holds neither $y_6$ nor $y_0$.

[verify12.log](verify12.log) replays both witnesses with `verify_bose.py`. It confirms that $t$ is primitive, that Bfile is exactly the $q$ logs of $t+\mathbb F_q$, and that each image holds exactly the 4 marks `120 17402255676 52206766487 104413532642`. Timing lines are stripped.

[repair12.log](repair12.log) is `bose_repair.py` on the new image, with timing lines stripped. The deletion slack for one extra mark is $q+1-1-\lceil 4m/5\rceil-0=23380$. For each missing mark $y\in\{y_0,y_3,y_4,y_6\}$, a disjoint packing of conflicts ($y+s=s_1+s_2$) of size 70570, 75587, 78069 and 78402 exceeds this slack. So 5 marks cannot be reached by deleting points from this image (REACHDENSE7 §5's test).

## 3. Still open [open]

- The non-unit pairs $(0,5)$ (P9aj) and $(4,5)$. Until both are scanned, whether any Bose image at this $q$ holds 5 marks stays open. Pairs $(1,3)$, $(2,3)$, $(6,7)$, $(0,4)$ and $(1,2)$ are complete, and none of them gives 5 marks. [Update (P9ap): aggregated in [REACHDENSE14](REACHDENSE14.md): all seven pair scans are complete with max 4, so no Bose image at $q=388961$ holds $\ge5$ marks; there are exactly 9 distinct 4-mark images, and deletion repair fails on all of them.]

## Reproduce (from this folder)

```sh
gcc -O2 -std=c99 -o bosescan bosescan.c
gcc -O2 -std=c99 -o bosescan_g bosescan_g.c
Y="1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642"
./bosescan 388961 1 3 0 0 $Y Bfile                                   # dump B
./bosescan_g 388961 1 2 20480 24576 $Y | cmp - bosescan_12_20480.log   # one chunk, ≈ 80 s idle (holds witness 1)
python3 -I combine12.py bosescan_12_*.log | cmp - combine12.log
python3 -I images23.py Bfile 71223066263 108613497350 138469713937 47994339049 16776851393 26100155733 924726107 28213288494 24584372473 4733980929 36192295189 63248520137 98041991669 138893849897 | cmp - images12.log
for cv in "36192295189 63248520137" "98041991669 138893849897"; do python3 -IB verify_bose.py 388961 1 19 $cv Bfile; done   # = verify12.log
python3 -B bose_repair.py 388961 1 19 36192295189 63248520137 Bfile    # = repair12.log
```

Nothing in Lean is touched.
