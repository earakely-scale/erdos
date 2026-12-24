# Finishing the 4-mark Bose scan of unit pair (6,7) at q = 388961 (REACHDENSE7 §6 item 1, second pair)

Erdős #530, BOUND P9af (t-f54a78a69e). Follow-up to [REACHDENSE7](REACHDENSE7.md) §3/§6 and [REACHDENSE8](REACHDENSE8.md), which did the same for $(2,3)$. Labels: **[exact computation]**, **[open]**.

**Outcome: the scan of unit pair $(6,7)$ is complete. Together with REACHDENSE7 §3 it covers every row $i\in[0,q)$ (checked by `combine67.py`) [exact computation]. Over the whole pair there are 6 four-mark WITNESS lines and none with $\ge5$ marks. All 6 are replayed by `verify_bose.py` with exactly 4 marks each. They give 3 distinct images. Two are REACHDENSE7's #4 and #5. One is NEW: $c=124456402471$, $v=8464905982$, marks $\{y_3,y_4,y_6,y_7\}$. Each of the 3 images is found twice, once as $c$ and once as its Frobenius conjugate $qc \bmod N$. `bose_repair.py` on the new image shows that deletion repair cannot add a 5th mark: for every candidate mark the packing lower bound (70601–78650) exceeds the slack 23380. So REACHDENSE7 §5's conclusion now covers every 4-mark image of pairs $(1,3)$, $(2,3)$ and $(6,7)$.**

Setting, marks and the `bosescan` binary are those of REACHDENSE5/7, unchanged: $q=388961$, $N=q^2-1$, $\mathbb F_{q^2}=\mathbb F_q[t]/(t^2-t-19)$, marks $y_0..y_7$ = `1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642`.

Files: `bosescan_67_p9_<I0>.log` (one log per slice, table in §1), [combine67.py](combine67.py) / [combine67.log](combine67.log), [images67.py](images67.py) / [images67.log](images67.log), [verify67.log](verify67.log), [bose_repair67.log](bose_repair67.log).

## 1. Coverage [exact computation]

Each slice ran `./bosescan 388961 6 7 I0 I1 <marks>`, with the same arguments as REACHDENSE7's `bosescan_67.log`. The binary was built fresh from `bosescan.c` and is cmp-identical to the one REACHDENSE8 used. Four slices were stopped by `timeout` after 11 chunks each. Four more resumed from the last completed chunk end. Lines after a slice's last chunk line belong to an unfinished chunk and are re-found by the resume slice.

| slice log | rows $i$ (completed chunks) | chunks |
|---|---|---:|
| [bosescan_67_p9_53248.log](bosescan_67_p9_53248.log) | $[53248,98304)$ | 11 |
| [bosescan_67_p9_98304.log](bosescan_67_p9_98304.log) | $[98304,126976)$ | 7 |
| [bosescan_67_p9_126976.log](bosescan_67_p9_126976.log) | $[126976,172032)$ | 11 |
| [bosescan_67_p9_172032.log](bosescan_67_p9_172032.log) | $[172032,196608)$ | 6 |
| [bosescan_67_p9_249856.log](bosescan_67_p9_249856.log) | $[249856,294912)$ | 11 |
| [bosescan_67_p9_294912.log](bosescan_67_p9_294912.log) | $[294912,323584)$ | 7 |
| [bosescan_67_p9_323584.log](bosescan_67_p9_323584.log) | $[323584,368640)$ | 11 |
| [bosescan_67_p9_368640.log](bosescan_67_p9_368640.log) | $[368640,388961)$ | 5 |
| REACHDENSE7 [bosescan_67.log](bosescan_67.log) | $[0,53248)\cup[196608,249856)$ | 26 |

`python3 -I combine67.py bosescan_67.log bosescan_67_p9_*.log` ([combine67.log](combine67.log)) checks three things. Each chunk line has pairs $=(q-1)\cdot$rows. The chunk intervals are pairwise disjoint. Their union is exactly $[0,q)=[0,388961)$. It prints 95 chunk lines and "FULL [0,q) covered".

| pair | rows | ordered pairs $(s,s')$ | 3-mark pairs* | $\ge4$-mark pairs | max |
|---|---|---:|---:|---:|---:|
| (6,7), REACHDENSE7 + this note | $[0,388961)$, all $q$ | 151290270560 $=(q-1)q$ | 353206 | 6 | 4 |

\*Partial count, with the early exit of REACHDENSE5 §3.

Rate: 3–6.5 min per 4096-row chunk per core at host load ≈ 9–13. The 69 new chunks took about 5.5 core-hours.

## 2. Witnesses and images [exact computation]

Every WITNESS line of the pair, deduplicated by $(c,v)$:

| $c$ | $v$ | marks | log (completed chunk) | image |
|---|---|---|---|---|
| 16776851393 | 26100155733 | 0 1 6 7 | REACHDENSE7 | R7 #4 |
| 924726107 | 28213288494 | 2 5 6 7 | REACHDENSE7 | R7 #5 |
| 64493625787 | 103858618254 | 2 5 6 7 | bosescan_67_p9_249856.log | R7 #5 ($c=q\cdot924726107 \bmod N$) |
| 72168256033 | 101745485493 | 0 1 6 7 | bosescan_67_p9_323584.log | R7 #4 ($c=q\cdot16776851393 \bmod N$) |
| **124456402471** | **8464905982** | **3 4 6 7** | bosescan_67_p9_323584.log | **NEW** |
| 63144248711 | 84110235742 | 3 4 6 7 | bosescan_67_p9_98304.log, chunk $[98304,102400)$ (also printed after the last chunk of p9_53248) | NEW ($c=q\cdot124456402471 \bmod N$) |

`verify_bose.py 388961 1 19 c v Bfile` replays each new line from scratch ([verify67.log](verify67.log), and the first block of [bose_repair67.log](bose_repair67.log) for $c=124456402471$). Each replay checks that $t$ is primitive, that the Bfile equals the $q$ logs of $t+\mathbb F_q$, and that the image holds exactly 4 marks. REACHDENSE7's two lines were already replayed in its `verify_witnesses.log`.

`images67.py` ([images67.log](images67.log)) compares full residue sets against all of REACHDENSE7's witnesses. Lines #0–#4 are REACHDENSE7's images #1, #2, #4, #5, #6 (its #3 is the same image as #2), and #5 is the new $c=124456402471$. Lines #6–#8 are the conjugates. Result: exactly one new image. The relation $c'=qc$ is the multiplier of REACHDENSE5 §2 (Frobenius fixes $B$ up to the shift $v$), checked directly as $qc\equiv c'$ and $qc'\equiv c \pmod N$. All three $(6,7)$ images contain $y_6,y_7$, as they must for a $(6,7)$ scan.

The marks of the new image are $\{y_3,y_4,y_6,y_7\}$ = `17402255677 34804511099 87011277249 104413532642`. Like REACHDENSE7's three $\{y_2..y_5\}$ images, its marks lie close to multiples of $y_2$ (about $1,2,5,6\cdot y_2$).

**No image holds $\ge5$ marks** (max 4 over the whole pair).

**Repair of the new image** (`python3 -B bose_repair.py 388961 1 19 124456402471 8464905982 Bfile`, [bose_repair67.log](bose_repair67.log)): the image meets no core site, and the deletion slack for one extra mark is $q+1-1-\lceil4m/5\rceil-0=23380$ ($0.0512m$). For each of the 4 missing marks $y\in\{y_0,y_1,y_2,y_5\}$, the disjoint packing of conflicts is 70601, 70608, 75831 and 78650 ($0.154$–$0.172\,m$), all larger than the slack. So **5 marks by deletion are impossible**, as for REACHDENSE7's images (§5). The conjugate line gives the same image, so it needs no separate run.

## 3. Still open [open]

- The non-unit pairs $(0,4),(0,5),(1,2),(4,5)$ (REACHDENSE7 §6), about 10 core-hours each with `bosescan_g`.
- So whether any Bose image at this $q$ holds 5 marks stays open. The unit pairs $(1,3)$, $(2,3)$ and $(6,7)$ are now complete, with none. [Update (P9ap): aggregated in [REACHDENSE14](REACHDENSE14.md): all seven pair scans are complete with max 4, so no Bose image at $q=388961$ holds $\ge5$ marks; there are exactly 9 distinct 4-mark images, and deletion repair fails on all of them.]
- The near-progression structure of the marks (every 4-mark image found so far uses marks close to small multiples of $y_2$) is [heuristic], not tested.

## Reproduce (from this folder)

```sh
gcc -O2 -std=c99 -o bosescan bosescan.c          # REACHDENSE5's scanner, unchanged
Y="1 120 17402255676 17402255677 34804511099 52206766487 87011277249 104413532642"
./bosescan 388961 1 3 0 0 $Y Bfile                # dump B (≈ 7 s)
./bosescan 388961 6 7 335872 339968 $Y            # the chunk holding the new witness: its WITNESS and chunk lines equal lines 6–7 of bosescan_67_p9_323584.log (rerun: identical, 73 s)
python3 -IB verify_bose.py 388961 1 19 124456402471 8464905982 Bfile   # witness replay (≈ 30–60 s)
python3 -B bose_repair.py 388961 1 19 124456402471 8464905982 Bfile    # repair of the new image (≈ 30–60 s)
python3 -I combine67.py bosescan_67.log bosescan_67_p9_*.log | cmp - combine67.log
python3 -I images67.py Bfile 71223066263 108613497350 138469713937 47994339049 16776851393 26100155733 924726107 28213288494 24584372473 4733980929 124456402471 8464905982 64493625787 103858618254 72168256033 101745485493 63144248711 84110235742 | cmp - images67.log
```

Nothing in Lean is touched.
