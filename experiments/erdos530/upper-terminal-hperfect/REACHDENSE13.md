# 4-mark Bose scan of the non-unit pair (4,5) at q = 388961 (REACHDENSE8 §3)

Erdős #530, BOUND P9am (t-ef6475f8f9). Follow-up to [REACHDENSE7](REACHDENSE7.md) §6 and [REACHDENSE8](REACHDENSE8.md) §3. This is the fourth and last non-unit pair, with $g=252$. Labels: **[exact computation]**, **[open]**.

**Outcome: the 4-mark Bose scan of the non-unit pair $(4,5)$ is complete. Its 95 chunk logs cover every row $i\in[0,q)$, and their pair counts sum to the scanner's same-residue total (`combine45.py`) [exact computation]. No image holds $\ge5$ marks (max 4). There are exactly 4 WITNESS lines with 4 marks, all with marks $y_2,y_3,y_4,y_5$. A full residue-set comparison shows that they are only 2 images, and both are already known: REACHDENSE8's images #0 and #1 of `images23.log`. There is no new image [exact computation]. `verify_bose.py` replays all 4 lines from scratch, each with exactly 4 marks. `bose_repair.py` was not rerun: it depends only on the image, and REACHDENSE7's `bose_repair.log` covers these images.**

Setting and marks are those of REACHDENSE5/7, unchanged: $q=388961$, $N=q^2-1$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, $B=\{b:t^b\in t+\mathbb F_q\}$, marks $y_0..y_7=$ `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`. Pair $(4,5)$ has $d=y_5-y_4=17402255388$ and $g=\gcd(d,N)=252$. The scanner is REACHDENSE7's [bosescan_g.c](bosescan_g.c), unchanged. It enumerates every same-residue ordered pair $(s,s')$ of $B$ mod $g$ and all $g$ lifts $u$ (REACHDENSE7 §2), so it visits every unit $(c,v)$ whose image holds both $y_4$ and $y_5$. [verify_bose.py](verify_bose.py) and [images23.py](images23.py) are unchanged as well.

Files: `bosescan_45_<I0>.log` (95 logs, one 4096-row chunk each, $I_0=0,4096,\dots,385024$), [combine45.py](combine45.py) / [combine45.log](combine45.log), [images45.log](images45.log), [verify45.log](verify45.log).

## 1. Coverage [exact computation]

Each chunk ran `./bosescan_g 388961 4 5 I0 I1 <marks>` with $I_1=\min(I_0+4096,q)$. Each run wrote to a temporary file, and the file was renamed to `bosescan_45_<I0>.log` only after the scanner printed its final `slice` line. Runs stopped by a turn's `timeout` left only temporary files. Those were deleted, and the chunk was rerun from its start. So every committed log is one complete, uninterrupted run.

`python3 -I combine45.py bosescan_45_*.log` ([combine45.log](combine45.log)) checks the following:
- every log has the same header ($q$, $|B|$ and its hash, pair, $g$, same-residue total);
- each log holds exactly one `chunk` line and one `slice` line, and they agree;
- the chunks are pairwise disjoint, and their union is $[0,q)$;
- the summed pair count equals the header's same-residue total.

It also lists every WITNESS line.

| ordered pairs scanned | images with 3 marks | with ≥4 marks | max marks |
|---|---|---|---|
| 600165280 | 349524 | 4 | 4 |

The scan ran over 4 turns, 4 workers at a time, at host load ≈ 9–11. Each chunk took ≈ 4–15 min of wall time.

## 2. Witnesses [exact computation]

| $c$ | $v$ | marks | chunk | image |
|---|---|---|---|---|
| 138469713937 | 47994339049 | $y_2,y_3,y_4,y_5$ | [143360,147456) | #1 of images23.log (REACHDENSE7) |
| 146194848497 | 123639668809 | $y_2,y_3,y_4,y_5$ | [163840,167936) | same image as #1 |
| 11121356023 | 32968167590 | $y_2,y_3,y_4,y_5$ | [176128,180224) | same image as #0 |
| 71223066263 | 108613497350 | $y_2,y_3,y_4,y_5$ | [294912,299008) | #0 of images23.log |

[images45.log](images45.log) runs `images23.py` on images #0–#4 of `images23.log` and REACHDENSE12's new image (#5), followed by the two witnesses that are not already among those lines (#6, #7). Each of them has the same full residue set as #1 or #0.

[verify45.log](verify45.log) replays all 4 witnesses with `verify_bose.py`. It confirms that $t$ is primitive, that Bfile is exactly the $q$ logs of $t+\mathbb F_q$, and that each image holds exactly the 4 marks `17402255676 17402255677 34804511099 52206766487`.

## 3. What this closes, and what stays open

By REACHDENSE7 §1 (`cover_check`), every image with $\ge5$ marks holds both marks of one of the unit pairs $(1,3),(2,3),(6,7)$ or of one of the non-unit pairs $(0,4),(0,5),(1,2),(4,5)$. A complete scan of a pair visits every image that holds both of its marks, and it would report such an image with $\ge5$ marks. The completed scans are:
- $(1,3)$ (REACHDENSE5) and $(2,3)$ (REACHDENSE8);
- $(6,7)$ ([REACHDENSE9](REACHDENSE9.md)), $(0,4)$ ([REACHDENSE10](REACHDENSE10.md)) and $(1,2)$ ([REACHDENSE12](REACHDENSE12.md));
- $(4,5)$, this note.

Every one of them has max 4 marks. The only scan left is $(0,5)$, which is REACHDENSE11 (P9aj, t-9d164c7fce, submitted with max 4 and under review at the time of writing). Once it lands, **no Bose–Chowla image $cB+v$ at $q=388961$ holds $\ge5$ of the 8 marks** [exact computation, conditional on REACHDENSE11]. Until then this stays **[open]** for that one pair. [Update (P9ap): aggregated in [REACHDENSE14](REACHDENSE14.md): all seven pair scans are complete with max 4, so no Bose image at $q=388961$ holds $\ge5$ marks; there are exactly 9 distinct 4-mark images, and deletion repair fails on all of them.]

## Reproduce (from this folder)

```sh
gcc -O2 -std=c99 -o bosescan bosescan.c
gcc -O2 -std=c99 -o bosescan_g bosescan_g.c
Y="1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642"
./bosescan 388961 1 3 0 0 $Y Bfile                                     # dump B
./bosescan_g 388961 4 5 294912 299008 $Y | cmp - bosescan_45_294912.log   # one chunk (holds witness #0)
python3 -I combine45.py bosescan_45_*.log | cmp - combine45.log
python3 -I images23.py Bfile 71223066263 108613497350 138469713937 47994339049 16776851393 26100155733 924726107 28213288494 24584372473 4733980929 36192295189 63248520137 146194848497 123639668809 11121356023 32968167590 | cmp - images45.log
for cv in "71223066263 108613497350" "138469713937 47994339049" "146194848497 123639668809" "11121356023 32968167590"; do python3 -IB verify_bose.py 388961 1 19 $cv Bfile; done | cmp - verify45.log
```

Nothing in Lean is touched.
