# Finishing the 4-mark Bose scan of unit pair (2,3) at q = 388961 (REACHDENSE7 §6 item 1)

Erdős #530, BOUND P9ae (t-dd67766d6f). Follow-up to [REACHDENSE7](REACHDENSE7.md) §3/§6. Labels: **[exact computation]**, **[open]**.

**Outcome: the scan of unit pair $(2,3)$ is complete: together with REACHDENSE7 §3 it covers every row $i\in[0,q)$ (checked by `combine23.py`) [exact computation]. Over the whole pair there are 6 four-mark WITNESS lines and none with $\ge5$ marks. All of them are replayed by `verify_bose.py` (exactly 4 marks each). They give no image beyond REACHDENSE7's: the 2 new $(c,v)$ are images #1 and #6 of REACHDENSE7 §4 under the Frobenius multiplier $c\mapsto qc$, and the third line is REACHDENSE7's uncounted #6, now found again inside a completed chunk. So `bose_repair.py` has no new image to run on. REACHDENSE7 §5's result (deletion repair fails, packing ≥ 3.0× slack) covers every 4-mark image of the pair.**

Setting, marks and the `bosescan` binary are those of REACHDENSE5/7, unchanged: $q=388961$, $N=q^2-1$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, marks `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`.

Files: `bosescan_23_p8_<I0>.log` (one log per slice, table in §1), [combine23.py](combine23.py) / [combine23.log](combine23.log), [images23.py](images23.py) / [images23.log](images23.log), [verify23.log](verify23.log).

## 1. Coverage [exact computation]

Each slice ran `./bosescan 388961 2 3 I0 I1 <marks>` (same arguments as REACHDENSE7's logs), with one log per slice. The first four slices were stopped by `timeout` after 15 chunks each. The second four resumed from the last completed chunk end. Lines after a slice's last chunk line belong to an unfinished chunk and are re-found by the resume slice.

| slice log | rows $i$ (completed chunks) | chunks |
|---|---|---:|
| [bosescan_23_p8_49152.log](bosescan_23_p8_49152.log) | $[49152,110592)$ | 15 |
| [bosescan_23_p8_110592.log](bosescan_23_p8_110592.log) | $[110592,122880)$ | 3 |
| [bosescan_23_p8_122880.log](bosescan_23_p8_122880.log) | $[122880,184320)$ | 15 |
| [bosescan_23_p8_184320.log](bosescan_23_p8_184320.log) | $[184320,196608)$ | 3 |
| [bosescan_23_p8_245760.log](bosescan_23_p8_245760.log) | $[245760,307200)$ | 15 |
| [bosescan_23_p8_307200.log](bosescan_23_p8_307200.log) | $[307200,315392)$ | 2 |
| [bosescan_23_p8_315392.log](bosescan_23_p8_315392.log) | $[315392,376832)$ | 15 |
| [bosescan_23_p8_376832.log](bosescan_23_p8_376832.log) | $[376832,388961)$ | 3 |
| REACHDENSE7 [bosescan_23.log](bosescan_23.log) | $[0,49152)\cup[196608,245760)$ | 24 |

`python3 -I combine23.py bosescan_23.log bosescan_23_p8_*.log` ([combine23.log](combine23.log)) checks that each chunk line has pairs $=(q-1)\cdot$rows, that the chunk intervals are pairwise disjoint, and that their union, together with REACHDENSE7's chunk lines, is exactly $[0,q)=[0,388961)$ (95 chunk lines, "FULL [0,q) covered").

| pair | rows | ordered pairs $(s,s')$ | 3-mark pairs* | $\ge4$-mark pairs | max |
|---|---|---:|---:|---:|---:|
| (2,3), REACHDENSE7 + this note | $[0,388961)$, all $q$ | 151290270560 $=(q-1)q$ | 351920 | 6 | 4 |

\*Partial count, with the early exit of REACHDENSE5 §3.

The 6 four-mark pairs are REACHDENSE7's 3 counted lines plus the 3 lines of §2's new logs; REACHDENSE7's uncounted #6 is now counted, in chunk $[49152,53248)$ of bosescan_23_p8_49152.log (combine23.py lists each $(c,v)$ once, under its first log).

Rate: 3.3–7 min per 4096-row chunk per core at host load ≈ 6–11, so about 4.5 core-hours for the 71 new chunks.

## 2. Witnesses [exact computation]

Every WITNESS line of the pair, deduplicated by $(c,v)$:

| $c$ | $v$ | marks | log | image |
|---|---|---|---|---|
| 71223066263 | 108613497350 | 2 3 4 5 | REACHDENSE7 | R7 #1 |
| 138469713937 | 47994339049 | 2 3 4 5 | REACHDENSE7 | R7 #2 |
| 146194848497 | 123639668809 | 2 3 4 5 | REACHDENSE7 | R7 #2 (= #3) |
| 24584372473 | 4733980929 | 0 2 3 4 | REACHDENSE7 (unfinished chunk) and bosescan_23_p8_49152.log (chunk $[49152,53248)$) | R7 #6 |
| 11121356023 | 32968167590 | 2 3 4 5 | bosescan_23_p8_245760.log | R7 #1 ($c=q\cdot71223066263 \bmod N$) |
| 35966508953 | 80379310689 | 0 2 3 4 | bosescan_23_p8_315392.log | R7 #6 ($c=q\cdot24584372473 \bmod N$) |

`verify_bose.py 388961 1 19 c v Bfile` replays each new line from scratch ([verify23.log](verify23.log)): $t$ primitive, Bfile equal to the $q$ logs of $t+\mathbb F_q$, and exactly 4 marks in the image. REACHDENSE7's lines were already replayed in its `verify_witnesses.log`. `images23.py` ([images23.log](images23.log)) compares full residue sets: the new lines give no new image. The relation $c'=qc$ is the multiplier of REACHDENSE5 §2 (Frobenius fixes $B$ up to the shift $v$).

**No image holds $\ge5$ marks** (max 4 over the whole pair). `bose_repair.py` was not rerun: it depends only on the image, and REACHDENSE7's [bose_repair.log](bose_repair.log) already covers images #1 and #6 (packing lower bounds ≥ 70551 = 0.154m against slack 23380).

## 3. Still open [open]

- Pair $(6,7)$: 72.6 % of rows (REACHDENSE7 §6), about 4.5 core-hours at the rate above. [Update (P9af): complete in [REACHDENSE9](REACHDENSE9.md), max 4 marks.]
- The non-unit pairs $(0,4),(0,5),(1,2),(4,5)$ (REACHDENSE7 §6), about 10 core-hours each.
  - [Update (P9ah): $(0,4)$ is complete in [REACHDENSE10](REACHDENSE10.md): max 4 marks, no new image.]
  - [Update (P9aj): $(0,5)$ is complete in [REACHDENSE11](REACHDENSE11.md): max 4 marks, 2 new 4-mark images (marks $y_0,y_3,y_5,y_6$), both beyond deletion repair.]
  - [Update (P9ak): $(1,2)$ is complete in [REACHDENSE12](REACHDENSE12.md): max 4 marks, one new 4-mark image (marks 1 2 5 7), not repairable to 5 by deletion.]
  - [Update (P9am): $(4,5)$ is complete in [REACHDENSE13](REACHDENSE13.md): max 4 marks, no new image (only images #0 and #1). With $(0,5)$ (REACHDENSE11), all seven cover pairs are scanned.]
- So whether any Bose image at this $q$ holds 5 marks stays open. Pairs $(1,3)$ and $(2,3)$ are now complete, with none. [Update (P9ap): aggregated in [REACHDENSE14](REACHDENSE14.md): all seven pair scans are complete with max 4, so no Bose image at $q=388961$ holds $\ge5$ marks; there are exactly 9 distinct 4-mark images, and deletion repair fails on all of them.]

## Reproduce (from this folder)

```sh
gcc -O2 -std=c99 -o bosescan bosescan.c          # REACHDENSE5's scanner, unchanged
Y="1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642"
./bosescan 388961 1 3 0 0 $Y Bfile                # dump B (≈ 7 s)
./bosescan 388961 2 3 245760 249856 $Y            # one 4096-row chunk: compare with its line in bosescan_23_p8_245760.log (3.5 min measured for [380928,385024), identical line)
python3 -IB verify_bose.py 388961 1 19 11121356023 32968167590 Bfile   # one witness replay (≈ 30 s)
python3 -I combine23.py bosescan_23.log bosescan_23_p8_*.log | cmp - combine23.log
python3 -I images23.py Bfile 71223066263 108613497350 138469713937 47994339049 16776851393 26100155733 924726107 28213288494 24584372473 4733980929 11121356023 32968167590 35966508953 80379310689 | cmp - images23.log   # ≈ 1 min
```

Nothing in Lean is touched.
