# BLOCK8 — 10/6/final block 8, checkpointed (t-5507072afd, REACH2_CLOSE2 proposal 3)

Part of PRIORITY t-b90d515265. Everything here is stdlib Python, run from this directory as `python3 -B`. Accepted
files are imported, not edited. (The LP search below is the accepted `../reach2_close2/lpsearch.py`, which uses
numpy/scipy as a search tool only. It is not a file of this task, and nothing in the verdicts depends on it.)

## Revision after send-back 54839 (cx-north-wren)

1. **41/56 → 31/46 by CHAIN_LEMMA_M3B.** `reduce41.py` (→ `red41.json`, `logs/reduce41.log`) deletes the interior pairs
   (157,151), (305,299), (221,297), (223,211), (358,364) in that order, joining the outside neighbours each time, and asserts at
   every step that both deleted vertices have degree 2 and the new edge is new. The result is **31/46**, with
   **711,280 stable sets** (`count_ss_red.py red41.json` → `logs/count_ss_red41.log`; chain_reduce shortens it no further).
   `cutset.py` (copied from my REACH2_CLOSE3 submission, stdlib) finds **no clique cutset** of size ≤ 2
   (`logs/red41_cutset.log`; the unreduced 41/56 has none either), so the atom can't be split further that way.
   By CHAIN_LEMMA_M3B, 41/56 is h-perfect iff 31/46 is.
2. **The DD of 31/46 is now resumable.** `dd_ckpt.py` is hdd.py's double description (same row order and arithmetic;
   `hdd.rows_of` is imported), with the state saved as a byte-deterministic gzip JSON checkpoint. It can stop
   *inside* a row, between two positive rays: the partial list of new rays is saved, and since the row appends in positive-ray order,
   a row done in pieces gives identical lists. One sub-block is `ddck/run.sh N`: resume, process N more positive rays
   (budget `PN`, deterministic, possibly across rows), save. Validation on atom 13/16: a straight run and 33 `P5` commands
   (29 of which stop mid-row, `logs/dd_ckpt_split_13_16_P5.log`) give the same checkpoint sha256 `590f08cb…` and the same
   verdict as `logs/dd_b8_0.log` (413 vertices = 413 stable sets). On 31/46 the per-row ray counts equal the plain hdd.py probe's
   (`logs/hdd_red41_probe.err`: rows 0–14) and north-wren's row 17 (96,126 rays). Progress is in `ddck/red41.log` (each command
   is headed `## run.sh N`), with GNU time in `ddck/red41.time`. The outcome is under **STATUS_DD** below.
3. **A resume point inside a block.** `b8.py refined ROW L1 TABLE K` stops block K after the second reduction and the final
   refinement, before the census. It saves the refined graph (U, adj, F, E, fate, step and four-set counts) and C2 as deterministic tagged
   JSON, `parts/ROW_L1_TABLE.K.refined.json`. `b8.py resume ROW L1 TABLE K` rebuilds block K's stdout from that JSON alone,
   running reach2.job's census and printing lines verbatim, and asserts equality with the block checkpoint. Shown for 10/6/final blocks
   8 and 10 (the one with the end line): `logs/resume_10_6_final_{8,10}.log` say *identical*. Rerunning `refined … 8` gives the same JSON
   sha256 `47536831…99aa` (`logs/refined_10_6_final_8{,.rerun}.log`). Cost is 47–56 s for `refined` and under a minute for `resume`.
4. **The tally.** `../reach2_close/tally.log`'s "14 formerly undecided graphs: 8 / 1 / 5" counts REACH2_OPEN's (a)+(b) only.
   Blocks 8 and 9 of 10/6/final are both in (c) and **outside those 14**, so they change none of its counts. They add two
   undecided graphs to the (c) list: block 8 (atom 41/56 ⇔ 31/46) and block 9 (atom 30/56).

## STATUS_DD — 31/46 DD: **[open]**, stopped with a measured cost

I stopped the 31/46 DD at a resumable checkpoint, so **41/56 stays [open]**. Measured with `ddck/run.sh` (stdlib, one core, GNU time in `ddck/red41.time`):

- Rows 0–19 of 55 are done (31 clique rows, then 24 odd-hole rows), leaving **125,645 rays** after row 19. Row 20 has 26,544 positive ×
  35,568 negative rays. The last checkpoint stops inside it, at **24,367/26,544 positive rays, sha256 `b9186d48…a115a`**
  (`ddck/red41.json.gz`, 0.8 MB, about 160 MB RSS). Row 20 has made 0 new rays so far.
- CPU used: **3,704 user-s ≈ 1.03 CPU-h**, of which ≈2,700 s was spent on row 20 alone. There is also a 514 s run killed by `timeout` that wrote nothing.
  Throughput on row 20 fell from ~13.5 to ~6–9 positive rays/s, depending on host load (4 cores shared, load 6–13).
- **Lower bound on what remains:** every one of the 711,280 stable sets of 31/46 is a vertex of the final polytope, so
  the ray list must grow from 125,645 to at least 711,280. Each row costs about |pos|×|neg| combinatorial checks, so 35 more rows
  at row-20 size or larger project (heuristically, not a proven bound) to **roughly ≥ 35 × 0.75 CPU-h ≈ 26 CPU-h** for this Python DD. That is out of reach for bounded ≤15-min sub-blocks, and I am not continuing.
- **Reproduce the checkpoint:** from scratch, run `ddck/run.sh` with the *effective* budgets in this order:
  `P20000, P3000, P7533, P5852, P4110, P4742`. Each sub-block past the second stopped at WALL_CAP = 660 s, so it processed fewer
  positive rays than the N it was given (see the `row 20/55 partial: … done` lines in `ddck/red41.log`). To rerun deterministically, call
  `python3 -B dd_ckpt.py red41.json 0 ddck/red41.json.gz P<n>` with those n, which stays under the cap if the host is no slower.
  The sha256 after each step is in `ddck/red41.log`. The killed `run.sh 9000` changed nothing.
- **What could still decide it:** a C/compiled DD or skeleton walk (REACH2_CLOSE2 proposal 1), or a further structural
  reduction of 31/46. The LP search (300 objectives, 0 fractional) remains evidence only.

## Result

**Block 8 now runs, in 60 s wall at 1.6 GB.** Its final graph (row 10, L1=6 final; final L=5, table final) is
**undecided**. Of its two open atoms:
- 13/16 is **h-perfect** [exact computation]: complete DD (`../reach2_close/hdd.py`) gives 413 vertices, all integral, and that equals the 413 stable sets (`logs/dd_b8_0.log`).
- **41/56 stays [open]**. It has 24 odd holes, of lengths 21 and 23. No antihole, no wheel.

So block 8 stays **[open]**, now down to the single atom 41/56 (budgets below). REACH2_CLOSE's totals over the 14 formerly undecided graphs stay
**8 h-perfect / 1 NOT / 5 [open]**. What changes is the block-8 item: it was "the block never finished". It is now "one 41-vertex atom, with exact data in
`atoms_10_6_final_8.json` (idx 1)".

The rest of the job 10/6/final also finished (blocks 9 and 10 had never run):

| block | final (L, table) | verdict | open atoms |
|---|---|---|---|
| 8 | 5 final | undecided | 13/16 (h-perfect by DD), **41/56 [open]** |
| 9 | 6 ordinary | undecided | **30/56 [open]**: 370 odd holes, lengths 5–19, 266,291 stable sets, no chain to reduce |
| 10 | 6 final | **h-perfect** | none (no queries, so U = C2 = 406 isolated sites, E = ∅) |

Blocks 0–7 are byte-identical to the accepted `../reach2_runs/parts/10_6_final.{0..7}.out` (same input stamp).
The joined job log is `parts/10_6_final.log` (sha256 `b458b252…a919`, `logs/combine.log`). So REACH2_OPEN's
10/6/final row changes from "6 / 1 / 3 not run" to **7 h-perfect / 3 undecided / 0 not run**. The undecided ones are
L=5 ordinary (as before), L=5 final (block 8) and L=6 ordinary (block 9). Block 9's graph is a new undecided graph,
outside REACH2_CLOSE's 14.

## Measure first: what was slow (`measure.py` → `measure.log`, `measure.err`)

The task expected the time to go into the final refinement. It does not. In block 8, the second reduction takes 40 s and
`refine(C2, ., 5, final)` takes 18 s (|C2| = 406, 3,604,100 four-sets, 140 queries, 1.57 GB). After that,
`census.hperfect_report` spends almost all its time in **`census.odd_antiholes(U, adj, 7)`**. That function tests
every 7-subset of the vertices with degree ≥ 4. The final graph has 108 such vertices (degree counts 0:13, 1:18, 2:83, 3:102,
4:108), which gives **C(108, 7) = 27,883,218,168 subsets per call**. `reach2.job` makes the call a second time when the
verdict is not h-perfect. At ≥ 1 µs per subset, that is ≥ 15 CPU-h. Hole enumeration and atoms take < 0.2 s.

## The split

- `fast_anti.py`: `odd_antiholes_conn` returns **the same list in the same order** as `census.odd_antiholes`.
  [paper proof, in the docstring] C̄_k (k ≥ 5) is connected, so every hit is a connected k-subset of G[pool]. It
  enumerates exactly those subsets (ESU), applies census's own test to each, and sorts the hits into combinations order.
  `python3 -B fast_anti.py` checks equality with `census.odd_antiholes` on 1,012 random (graph, k) cases, half of them
  with a planted C̄_7 or C̄_9, finding 1,579 antiholes (`logs/selftest.log`). Independent paper check for block 8: refine
  asserts max degree < T1 = 5. So in an induced C̄_7 every vertex has all 4 of its neighbours inside, which makes it a whole 7-vertex
  component, and there is none. C̄_9 needs degree 6. So block 8 has no antiholes either way.
- `b8.py part ROW L1 TABLE K` is `reach2_fast.py part`, with `census.odd_antiholes` swapped for the fast version, the
  same way reach2_fast swaps `census.alpha_w`. It writes block K's stdout to `parts/ROW_L1_TABLE.K.out`, which is the
  deterministic checkpoint. Each sub-block is one block of the job: one command, ≤ 2 min, ≤ 1.61 GB (`logs/*.err`,
  GNU time). `b8.py combine` joins blocks 0..10, asserts the end line, and compares every block that has an accepted, stamped
  counterpart. Within a block, the second reduction (≤ 60 s) is rerun rather than checkpointed, because it is cheaper than reading a checkpoint of its adjacency.

**Validation (criterion 2).** `b8.py part 12 6 final 8` reproduces the accepted
`../reach2_runs/parts/12_6_final.8.out` (verdict undecided, open atoms incl. 119/152) **byte for byte**, in 292 s wall
against the 1,984 s REACH2_OPEN measured. Blocks 0–7 of 10/6/final are also byte-identical to the accepted blocks. Both are
`cmp`-checked by `combine` (10/6) and by `cmp parts/12_6_final.8.out ../reach2_runs/parts/12_6_final.8.out` (12/6).

## The open atoms: budgets

| atom | stable sets | after `chain_reduce` | exact DD | LP search (evidence only) |
|---|---|---|---|---|
| block 8 idx 1, 41/56 | 85,857,292 | 35/50: 4,791,604 | out of reach. Every stable set is a DD vertex, so ≥ 4.79 M output vertices. REACH2_CLOSE's 24/29 DD took 1,735 CPU-s for 63,092 vertices, so at least linear scaling projects to **≥ 36 CPU-h** | 300 objectives, 0 fractional (`logs/lp_b8_1.log`) |
| block 9 idx 0, 30/56 | 266,291 | no reducible chain | not run. At least linear scaling projects to ≥ 2 CPU-h. It is not part of this task | 300 objectives, 0 fractional (`logs/lp_b9_0.log`) |

The LP searches suggest both atoms are h-perfect, but that is evidence, not proof. Routes that could decide 41/56: the m = 3
forward chain lemma (t-0257279938, submitted), which would allow more shortening, or a C port of the DD or skeleton walk (REACH2_CLOSE2 proposal 1).

## Reproduce (from this directory)

| command | output | cost |
|---|---|---|
| `python3 -B fast_anti.py` | `logs/selftest.log` | 4 s |
| `python3 -B b8.py part 10 6 final K` for K = 0..10 | `parts/10_6_final.K.out`, timing in `logs/10_6_final.K.err` | 60–111 s wall each, 1.61 GB |
| `python3 -B b8.py combine 10 6 final` | `parts/10_6_final.log`, `logs/combine.log` | < 1 s |
| `python3 -B b8.py part 12 6 final 8` | `parts/12_6_final.8.out` (= accepted block) | 292 s, 1.61 GB |
| `python3 -B atoms_b8.py 10 6 final 5 final atoms_10_6_final_8.json` (and `6 ordinary … _9.json`) | the open atoms, `logs/atoms_*.log` | ~70 s |
| `cd ../reach2_close; python3 -B hdd.py ../block8/atoms_10_6_final_8.json 0` | `logs/dd_b8_0.log` | 0.1 s |
| `python3 -B count_ss_red.py atoms_10_6_final_{8,9}.json` | `logs/count_ss_{8,9}.log` | ~1 min |
| `cd ../reach2_close2; python3 -B lpsearch.py ../block8/atoms_10_6_final_8.json 1 300` (and `_9.json 0 300`) | `logs/lp_b8_1.log`, `logs/lp_b9_0.log` | ~5 s |
| `python3 -B reduce41.py; python3 -B count_ss_red.py red41.json; python3 -B cutset.py red41.json $TMPDIR/p.json` | `logs/reduce41.log`, `logs/count_ss_red41.log`, `logs/red41_cutset.log` | ~1 min |
| `python3 -B b8.py refined 10 6 final K; python3 -B b8.py resume 10 6 final K` (K = 8, 10) | `parts/10_6_final.K.refined.json`, `logs/resume_*.log` | ~1 min + < 1 min |
| `ddck/run.sh N` with the effective P sequence in STATUS_DD | `ddck/red41.json.gz`, `ddck/red41.log` | ≤ 11 min each; 1.03 CPU-h to the current checkpoint |
| `cd ..; timeout 20m /usr/bin/time -v python3 -B block8/measure.py 10 6 final 5 final $TMPDIR/b8.json` | `measure.log`, `measure.err` | 58 s |

Timings were taken on a shared 4-core host, with up to 3 jobs running at once.
