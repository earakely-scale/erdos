# REACH2_OPEN — the cells REACH2 left [open] (t-7ed0aa47c4)

Instance: REACH2's ($M=600$, the rows/seeds/targets in each log line). Everything here is about that one instance. **No asymptotic claim rests on these data.**

## Summary
- **[exact computation]** (a) Of the 21 atoms REACH2's screens left [open], **11 are NOT h-perfect** and 10 stay [open]. The 10 open ones are 6 distinct labelled graphs: 19/33 ×4, 25/44 ×2, 24/29, 30/41, 24/41, 24/30 ($n$/edges).
- **[exact computation]** (b) The atoms screen of 13/6/final, 14/6/final and 16/6/final now finishes. These 3 logs have 10 undecided graphs with 20 open atoms:
  - 3 atoms are K4-minor-free and 7 have $G-v$ bipartite. Both are [literature + exact check of the hypothesis], by the screens (vi)/(vii) cited in REACH2.md.
  - 4 contain an induced $M_i$.
  - 2 are NOT h-perfect by the hole-union clip.
  - 4 stay [open]: $n=79$, 66, 139, and the 19/33 graph of (a).
- **[exact computation]** Updated totals over the 1,500 classified final graphs, using REACH2's reach2_atoms.log plus this file:
  - **1,430 h-perfect, 57 NOT h-perfect, 13 undecided** (9 from (a), 4 from (b)).
  - Before this task: 1,430 h-perfect, 40 NOT, 30 undecided (39 + 1 NOT, 20 + 10 undecided).
  - The 20 graphs of the two unfinished jobs are counted separately below.
- **[exact computation]** (c) **12/6/final finished** via `reach2_fast.py parts 12 6 final`, giving `reach2_runs/12_6_final.log`: 9 final graphs are h-perfect and 1 is undecided ($L=5$ final). Block 8 took **1,984 s wall (final stage 1,935 s)**, peak RSS 1.57 GB. The cost is in the final refinement, not in α_w.
- **[open]** The atoms screen of that one undecided graph (`reach2_atoms_ckpt.py --fast-alpha CK reach2_runs/12_6_final.log`) did not finish in 10 min. Its L5_final atom list is checkpointed.
- **[open]** 10/6/final: block 8 ran for more than 45 min (timeout). Blocks 0–7 are done.
- The longest-hole and odd-K4 data give no h-perfect closure. Every atom with ≤20 chains contains an odd-$K_4$ *subgraph* (see Screens tried), so a no-odd-$K_4$ ⇒ t-perfect theorem (Gerards–Shepherd 1998) cannot be applied. I also did not re-verify its exact statement: there was no literature access in this sandbox.

## How verdicts were obtained
- **(ix) LP weights**, `reach2_open.py lp 300` → `reach2_open_lp300.log`.
  - 300 weights per atom: all-ones, then seeded random weights in {0,1,1,2,3}, plus the tight-row weight at each fractional LP vertex.
  - It solves an exact Fractions LP over the clique and odd-hole rows and re-checks with `census.check_point`.
  - **0 of 21 closed** (10:01 wall, 25 MB). [exact computation]
- **(v') exact clipping with CLIP_MAX lifted**, `reach2_open.py clip 15` → `reach2_open_clip15.log`.
  - The $n=15$ atom (row 16, $L_1=3$ final, $L=6$ ordinary, atom 1) has a full-support fractional vertex on 10 sites, with $w\cdot x=16>\alpha_w=15$ (257 CPU-s, 47 MB).
  - `clip 25 reach2_atoms.log reach2_open_sub14.log` ran 30 min on the first remaining atom (19/33) without finishing (timeout, no output). So exact clipping at $n=19$ costs more than 30 min.
- **(x) hereditary hole-union search**, `reach2_open.py sub 14 90 [LOG]` → `reach2_open_sub14.log` on (a) and `reach2_open_subB14.log` on (b).
  - For each distinct open atom, it takes the induced subgraphs on unions of 2, then 3, odd holes with ≤14 vertices. Unions that are K4-minor-free or apex-bipartite are skipped (t-perfect).
  - Each union is clipped exactly. A full-support fractional vertex there is a certificate for the atom, since h-perfection is hereditary: G[S]'s polytope is a face of G's.
  - Budget: 90 CPU-s per atom. A rerun with ≤16 sites and 200 CPU-s found nothing new.
  - All certificates have $x\in\{1/3,2/3\}$ and $w\cdot x=\alpha_w+1$.
  - `python3 -B reach2_open.py check LOG` re-verifies every NOT line of a log with `census.check_point`: 6/6 in sub14, 1/1 in clip15, 2/2 in subB14. [exact computation]
  - Note: the `[open]` lines that say "budget reached" depend on CPU speed. The NOT lines and "all such unions tried" do not.
- **(b) screen**: `python3 -B reach2_atoms_ckpt.py --fast-alpha CKDIR reach2_runs/1[346]_6_final.log` → `reach2_atoms_b.log` (12m42 wall, 1.21 GB peak RSS). This is reach2_atoms' chain (screens (i)–(viii)) with per-final-graph and per-atom JSON checkpoints in CKDIR, keyed by sha256 of the log bytes and source.

## Why (b) stalled, and the fast α_w
`census.alpha_w` prunes with the sum of the remaining weights. On sparse atoms with ~80 vertices that is exponential: one atom of 13/6/final ran for more than 20 min with no output. `alpha_w_fast` (in `reach2_atoms_ckpt.py`) computes the same number:
- it splits into components;
- it branches on a vertex of maximum degree;
- it finishes paths and cycles by a linear DP.

`python3 -B reach2_atoms_ckpt.py selftest` asserts equality with `census.alpha_w` on 3,000 seeded random graphs. With `--fast-alpha` (or through `reach2_fast.py`), `census.alpha_w` is replaced in-process. Accepted files are not edited.

## Reproduction (criterion 2) [exact computation]
- `python3 -B reach2_atoms_ckpt.py [--fast-alpha] CK reach2_runs/1_6_final.log reach2_runs/19_3_final.log` is **byte-identical** to `python3 -B reach2_atoms.py 1` on the same logs in three runs: without fast α fresh (3m48), without it resumed from checkpoints (2m26), and with `--fast-alpha` fresh (2m04, 1.21 GB).
- `python3 -B reach2_fast.py job 0 3 final` is **byte-identical** to `reach2_runs/0_3_final.log` (1m21, 1.60 GB).
- `reach2_fast.py parts R L1 T` uses run_reach2.sh's input stamp, computed by the same shell line, so blocks from either path are interchangeable.
- Suggested sample for criterion 4: `python3 -B reach2_open.py clip 15` (one NOT, ~5 min) and `python3 -B reach2_open.py check reach2_open_sub14.log` (6 NOT, seconds). For a full rerun of the 2-union search: `python3 -B reach2_open.py sub 14 90` (about 10 min).

## (a) the 21 formerly-open atoms
Atom = index within its final graph; "longest" = longest odd hole. Full sites/edges and the certificate $(x,w)$ for every row are in the named logs. Input (M, target, seed, row, $L_1$, $L$, tables) is on each log line.

| row | $L_1$ table | final $L$ table | atom | $n$ | edges | longest | verdict |
|---|---|---|---|---|---|---|---|
| 1 | 5 final | 5 ordinary | 0 | 19 | 33 | 11 | [open]: LP 300 weights none; 11 hole unions (≤14 sites) clipped, all h-perfect (budget 90.0 CPU-s reached) |
| 1 | 6 final | 5 final | 2 | 24 | 29 | 19 | [open]: LP 300 weights none; 0 hole unions (≤14 sites) clipped, all h-perfect (all such unions tried) |
| 1 | 6 final | 5 ordinary | 0 | 19 | 33 | 11 | [open]: LP 300 weights none; 11 hole unions (≤14 sites) clipped, all h-perfect (budget 90.0 CPU-s reached) |
| 1 | 6 ordinary | 5 ordinary | 0 | 25 | 44 | 15 | [open]: LP 300 weights none; 8 hole unions (≤14 sites) clipped, all h-perfect (budget 90.0 CPU-s reached) |
| 2 | 3 final | 6 ordinary | 0 | 33 | 49 | 19 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 11 sites, w·x=18 > α_w=17 |
| 2 | 5 final | 6 ordinary | 0 | 30 | 47 | 17 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 9 sites, w·x=14 > α_w=13 |
| 10 | 5 final | 5 ordinary | 0 | 19 | 33 | 11 | [open]: LP 300 weights none; 11 hole unions (≤14 sites) clipped, all h-perfect (budget 90.0 CPU-s reached) |
| 10 | 6 ordinary | 5 ordinary | 0 | 25 | 44 | 15 | [open]: LP 300 weights none; 8 hole unions (≤14 sites) clipped, all h-perfect (budget 90.0 CPU-s reached) |
| 11 | 3 final | 6 ordinary | 0 | 30 | 41 | 23 | [open]: LP 300 weights none; 0 hole unions (≤14 sites) clipped, all h-perfect (all such unions tried) |
| 11 | 4 final | 6 ordinary | 0 | 30 | 44 | 17 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 11 sites, w·x=18 > α_w=17 |
| 14 | 5 final | 5 ordinary | 0 | 19 | 33 | 11 | [open]: LP 300 weights none; 11 hole unions (≤14 sites) clipped, all h-perfect (budget 90.0 CPU-s reached) |
| 14 | 6 ordinary | 5 ordinary | 0 | 24 | 41 | 15 | [open]: LP 300 weights none; 1 hole unions (≤14 sites) clipped, all h-perfect (budget 90.0 CPU-s reached) |
| 16 | 3 final | 6 ordinary | 1 | 15 | 23 | 11 | **NOT** [exact computation]: exact clipping of the whole atom, full-support vertex on 10 sites, w·x=16 > α_w=15 (also a 12-site hole-union certificate) |
| 16 | 4 final | 5 ordinary | 0 | 20 | 27 | 13 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 12 sites, w·x=17 > α_w=16 |
| 16 | 4 final | 6 ordinary | 0 | 30 | 47 | 17 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 9 sites, w·x=14 > α_w=13 |
| 16 | 5 final | 5 ordinary | 0 | 20 | 27 | 13 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 12 sites, w·x=17 > α_w=16 |
| 16 | 5 final | 6 ordinary | 0 | 30 | 47 | 17 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 9 sites, w·x=14 > α_w=13 |
| 18 | 5 final | 5 ordinary | 0 | 20 | 27 | 13 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 12 sites, w·x=17 > α_w=16 |
| 18 | 6 final | 5 ordinary | 0 | 20 | 27 | 13 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 12 sites, w·x=17 > α_w=16 |
| 19 | 3 final | 6 ordinary | 0 | 35 | 63 | 23 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 12 sites, w·x=20 > α_w=19 |
| 23 | 6 ordinary | 5 ordinary | 0 | 24 | 30 | 21 | [open]: LP 300 weights none; 0 hole unions (≤14 sites) clipped, all h-perfect (all such unions tried) |

## (b) the 20 open atoms of 13/14/16_6_final
14 were closed by REACH2's own screens (vi)/(vii)/(iii), as listed in `reach2_atoms_b.log`. The 6 left after them:

| row | $L_1$ table | final $L$ table | atom | $n$ | edges | longest | verdict |
|---|---|---|---|---|---|---|---|
| 13 | 6 final | 4 final | 0 | 79 | 84 | 75 | [open]: 0 hole unions (≤14 sites) clipped, all h-perfect (all such unions tried) |
| 14 | 6 final | 4 final | 0 | 66 | 71 | 55 | [open]: 0 hole unions (≤14 sites) clipped, all h-perfect (all such unions tried) |
| 14 | 6 final | 5 ordinary | 0 | 19 | 33 | 11 | [open]: 11 hole unions (≤14 sites) clipped, all h-perfect (budget 90.0 CPU-s reached) |
| 16 | 6 final | 4 final | 0 | 139 | 153 | 125 | [open]: 0 hole unions (≤14 sites) clipped, all h-perfect (all such unions tried) |
| 16 | 6 final | 5 ordinary | 0 | 20 | 27 | 13 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 12 sites, w·x=17 > α_w=16 |
| 16 | 6 final | 6 ordinary | 0 | 30 | 47 | 17 | **NOT** [exact computation]: clip of induced union of 2 odd holes, 9 sites, w·x=14 > α_w=13 |

The 3 large open atoms are sparse:
- 79/84 (cyclomatic number 6), 66/71 (6) and 139/153 (15).
- Their odd holes are long (longest 75, 55, 125).
- They have no hole union with ≤14 sites.
- 79/84 and 66/71 contain an odd-$K_4$ subgraph (exhaustive over chain subsets).

## (c) the two jobs: 12/6/final done, 10/6/final [open]
Blocks are in `reach2_runs/parts/`, stamped. Block $k$ is the $k$-th final $(L,\text{table})$.

| job | blocks done | final graphs: h-perfect / undecided / not run |
|---|---|---|
| 10/6/final | 0–7 | 6 / 1 ($L=5$ ordinary) / 3 ($L=5$ final, $L=6$ both) |
| 12/6/final | 0–10, joined: `reach2_runs/12_6_final.log` | 9 / 1 ($L=5$ final; atoms screen >10 min, [open]) / 0 |

Measured: block 8 of 12/6/final took 1,984 s wall. Block 8 of 10/6/final ran more than 45 min. Blocks 0–7 take about 1.5 min each, including the 70–90 s second reduction. The host is shared and has 4 cores, at load ~4. To resume, run `python3 -B reach2_fast.py parts 10 6 final` (or `./run_reach2.sh parts ...`). The undecided graphs in these blocks were not screened.

## Screens tried that closed nothing
- **LP with 300 weights**: 0/21.
- **Odd-$K_4$**: exhaustive search over subsets of degree-2 chains, for atoms with ≤20 chains. An odd-$K_4$ subgraph was found in every case tried: 79/84, 66/71, 20/27, 24/29, 15/23, 24/30. So no no-odd-$K_4$ theorem applies to them. The atoms with 29–58 chains were not searched.
