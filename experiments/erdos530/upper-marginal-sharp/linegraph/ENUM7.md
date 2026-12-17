# Every rule on the three 7-vertex odd sets with 8 edges (t-9215289d12)

**Result [exact computation].** For all three graphs, every generic maximum-weight matching rule on L(H) (89,224, 119,674 and 127,420 labelled rules) satisfies x(E(H)) ≤ 3 on the whole box [0,1]⁸. Such a rule keeps, from the retained edges, the matching of largest a-weight for a generic a > 0 (../antihole/NOTES.md §2), and that matching need not have maximum cardinality.

## The facet

[NOTES.md](NOTES.md) §1 reduces (C_max) on a line graph L(H) to the odd-set facets x(E(S)) ≤ (|S| − 1)/2 of H's matching polytope. [exact7](../exact7/NOTES.md) settles every facet whose H[S] has at most 7 edges. The three 2-connected factor-critical H on 7 vertices with 8 edges are lg_check.py's H7:*:m8 graphs: C₇ plus a chord of either type, and θ(2,3,3). Before this file they were only sampled, with 300 rules each (logs/bern_max_H7_*_m8_*.log). Every 5-vertex S inside them has H[S] with at most 5 edges, so the only new facet is the full one, x(E(H)) ≤ 3. On L(H) (8 vertices, vertex i = edge i of H) this is the rank inequality x(V) ≤ α(L(H)) = ν(H) = 3.

| H (lg_check.py) | edges of H | graph6 of L(H) | \|Aut\| used |
|---|---|---|---|
| H7:C7+1:m8#1 | (0,1) (0,2) (0,3) (1,2) (1,4) (3,5) (4,6) (5,6) | `G}c_OK` | 2 |
| H7:C7+1:m8#2 | (0,1) (0,2) (0,3) (1,4) (1,5) (2,4) (3,6) (5,6) | `G{dP?S` | 2 |
| H7:theta(2,3,3):m8#1 | (0,1) (0,2) (0,3) (1,4) (2,5) (3,6) (4,5) (4,6) | `G{O_ok` | 4 |

[enum7_specs.py](enum7_specs.py) builds these from lg_check.py and asserts α = 3 and that H is 2-connected and factor-critical (logs/enum7_specs.log). The facet spec is `g6:<graph6>:1,1,1,1,1,1,1,1:3`.

## Method

../antihole/enum_fast.py and ../antihole/bern_fast.py run unchanged (for θ, enum_fast.py runs through the wrapper [enum7_fast.py](enum7_fast.py); see the θ section), with their certificates and verdict rules from ../antihole/NOTES.md §2 [cited]. Every leaf has an exact integer witness, every pruned branch has an exact Farkas certificate, and the Bernstein coefficients are exact integers. The one code change is in ../antihole/graphs.py: the `g6:` facet spec asserted n ≤ 7, and it now admits n ≤ 8. No named graph goes through that line, so every existing name's output is unchanged. When a timeout stops enum_fast's single-process final phase after the last job file is written, ../join/merge_par.py (unchanged) runs that phase in parallel. It does the same per-leaf exact checks and writes the same list. The weights are all positive, so Lemma 1e of ../antihole extends the generic-rule verdict to every rule on (0,1]⁸, and continuity covers the boundary (as in ../join/NOTES.md §5d).

**Control** (logs/enum7_C7_control.log, logs/std7_C7_control.log): C₇ through the same g6 path (`g6:FhCKG:1,1,1,1,1,1,1:3`) gives 2,072 rules and 148 classes. The list is identical to ../antihole/logs/rules_fast_C7.json, and cycle_sample_std.py on it reproduces ../antihole/logs/std_C7.log line for line.

## Measure first [numerical estimate]

These numbers were posted in the task thread (msg 47318) before the full runs. `sample_count.py` gives labelled rules, distinct / Chao1, from 60k samples (logs/sample7_*.log) and 300k samples (logs/sample7_*_300k.log):

| H | 60k | 300k |
|---|---|---|
| #1 | 17,739 / 37,252 | 40,721 / 60,330 |
| #2 | 21,052 / 47,804 | 51,290 / 80,102 |
| θ | 21,786 / 50,255 | 54,093 / 85,271 |

The exact counts are 89,224 (#1), 119,674 (#2) and 127,420 (θ) rules: 1.48×, 1.49× and 1.49× the 300k Chao1, and 2.19×, 2.33× and 2.36× the distinct count. Chao1 underestimates all three by about a third.

## Results

### H7:C7+1:m8#1 [exact computation]
- `enum` (logs/enum7_H7_C7_1_m8_1.log): 222 branching subsets, split depth 16, 1,625 jobs. They took 2,873 job-seconds with 3 workers at load ~20–23, which is 32 ms per labelled rule. The 1,500 s timeout then stopped the single-process final phase. `merge` (logs/merge7_H7_C7_1_m8_1.log, merge_par.py, 4 processes, 122 s) found all 1,625 job files and re-checked every leaf exactly. It gives **89,224 rules, 44,612 up to the 2 symmetries** (89,224 = 2 × 44,612, so no rule is fixed by the nontrivial symmetry), with 20,506,412 pruned branches, each with an exact certificate. The class list is not committed (sha256 of the JSON: ad03bda6…aa96).
- `bern` (logs/bern7_H7_C7_1_m8_1_<i>.log, i = 0…31): the class list in 32 interleaved chunks rules[i::32], each with --crosscheck, 4 at a time. **All 32 chunks: ALL VERIFIED, rc 0.** Each chunk has 1,394 or 1,395 classes (28 × 1,394 + 4 × 1,395 = 44,612, the whole list, which the runner checks). Every class is verified on the whole box [0,1]⁸ with no split (boxes-per-rule histogram {1: …} in every chunk). The chunks took 8,348 chunk-seconds (153–331 s each) at load ~17–23 on 4 cores.
- Negative control (logs/bern7_H7_C7_1_m8_1_neg.log): the spec with rhs 2 on rules[::100] (447 classes) gives a corner violation for all 447 classes and NOT ALL VERIFIED with rc 1 (47 s). The failure is genuine, because the bound 3 is attained at a box corner. Take a 3-edge matching M of H, e.g. edges 1, 4, 5 = (0,2), (1,4), (3,5) of #1, and the corner π = 1_M. Then exactly M is retained, M is independent in L(H), every rule picks all of M (bern_fast.py asserts that every listed rule is maximal), and x(E(H)) = 3 > 2.

### H7:C7+1:m8#2 [exact computation]
- `enum` (logs/enum7_H7_C7_1_m8_2.log, two pieces, 2 workers): 221 branching subsets, split depth 16, 1,774 jobs, 4,583 job-seconds (38 ms per labelled rule). Piece 1 hit its 1,050 s timeout. Piece 2 wrote the last job file, and then I stopped its single-process final phase by hand; the log's last line says so. `merge` (logs/merge7_H7_C7_1_m8_2.log, 4 processes, 122 s) re-checked every leaf exactly. It gives **119,674 rules, 59,837 up to the 2 symmetries** (again no fixed rule), with 28,807,840 pruned branches, each with an exact certificate (sha256 of the class list: ee23b5f5…12c2).
- `bern` (logs/bern7_H7_C7_1_m8_2_<i>.log, i = 0…63): the class list in 64 interleaved chunks rules[i::64], each with --crosscheck, 2–4 at a time. **All 64 chunks: ALL VERIFIED, rc 0.** Each chunk has 934 or 935 classes (61 × 935 + 3 × 934 = 59,837, the whole list, which the runner checks). Unlike #1, some classes need subdivision: 45,284 are verified on the whole box with no split, and the others need 3–51 boxes, at depth at most 5. The merged boxes-per-rule histogram is `{1: 45284, 3: 2303, 7: 914, 9: 441, 11: 3041, 13: 180, 15: 3333, 17: 469, 19: 296, 21: 16, 23: 1575, 25: 576, 27: 101, 29: 616, 31: 65, 33: 43, 35: 31, 39: 250, 45: 247, 51: 56}`. The chunks took 19,374 chunk-seconds (184–391 s each) at load ~16–23 on 4 cores.
- Negative control (logs/bern7_H7_C7_1_m8_2_neg.log): rhs 2 on rules[::100] (599 classes) gives a corner violation for all 599 and NOT ALL VERIFIED with rc 1 (54 s). A witness corner is π = 1_M for the 3-matching M = edges 0, 5, 6 = (0,1), (2,4), (3,6).

### H7:theta(2,3,3):m8#1 [exact computation]
- `enum` (logs/enum7_H7_theta_m8_1.log, five pieces): 222 branching subsets, split depth 16, 1,848 jobs, 4,684 job-seconds (37 ms per labelled rule). Pieces 1–2 ran plain enum_fast.py and stopped at job 61 (below). Pieces 3–5 ran [enum7_fast.py](enum7_fast.py) with 2 workers. Piece 5 found all 1,848 job files and was stopped in the single-process final phase by its timeout. `merge` (logs/merge7_H7_theta_m8_1.log, 4 processes, 178 s) re-checked every leaf exactly. It gives **127,420 rules, 31,855 up to the 4 symmetries** (127,420 = 4 × 31,855, so no rule is fixed by a nontrivial symmetry), with 33,692,195 pruned branches, each with an exact certificate (sha256 of the class list: 2d7f5d88…8299). The fallback was used 3 times (3 `presolve-off fallback:` lines; the other 3 matches of that phrase are the piece headers).
- `bern` (logs/bern7_H7_theta_m8_1_<i>.log, i = 0…31): the class list in 32 interleaved chunks rules[i::32], each with --crosscheck, 2–5 at a time. **All 32 chunks: ALL VERIFIED, rc 0.** Each chunk has 996 or 995 classes (15 × 996 + 17 × 995 = 31,855, the whole list, which the runner checks). 17,836 classes are verified on the whole box with no split, and the others need 3–29 boxes, at depth at most 4. The merged boxes-per-rule histogram is `{1: 17836, 3: 3724, 5: 1390, 7: 2726, 9: 1195, 11: 2341, 13: 140, 15: 1272, 17: 494, 19: 324, 21: 55, 25: 230, 27: 113, 29: 15}`. The chunks took 11,128 chunk-seconds (213–439 s each). To finish within a turn, chunks 28–31 were started by a second copy of the runner loop with the same per-chunk command and log format, and each chunk log has exactly one `rc=` line.
- Negative control (logs/bern7_H7_theta_m8_1_neg.log): rhs 2 on rules[::100] (319 classes) gives a corner violation for all 319 and NOT ALL VERIFIED with rc 1 (31 s). A witness corner is π = 1_M for M = edges 0, 4, 5 = (0,1), (2,5), (3,6).
- **HiGHS presolve error.** The first piece (plain enum_fast.py) stopped at job 61 with `AssertionError: no Farkas certificate found`. At that node HiGHS with presolve reports the 24 rows d·a ≥ 1 (a ≥ 1) infeasible, and the Farkas LP is infeasible as well. By Farkas' lemma one of the two is feasible. With presolve off, HiGHS finds a = (9,8,6,2,3,5,6,4), which satisfies all 24 rows in exact integer arithmetic, so the node is feasible. The failure is deterministic (diagnosis: rerun job 61 alone). enum7_fast.py runs enum_fast.py unchanged and adds one fallback, used only where enum_fast.py would stop: it solves the same LP with presolve off and keeps the point only if enum_fast's exact integer check passes. Every fallback prints a `presolve-off fallback:` line with its exact point to the log. The error cannot make a result unsound. A branch is pruned only with an exactly checked certificate, so a wrong "infeasible" from HiGHS can only stop a run, as it did here. #1 and #2 never hit it.

## Replay

```sh
./run_enum7.sh control
./run_enum7.sh specs
JOBS7=/path/jobs RULES7=/path/rules ./run_enum7.sh enum  H7_C7_1_m8_1 3   # resumable; rerun after a timeout
JOBS7=/path/jobs RULES7=/path/rules ./run_enum7.sh merge H7_C7_1_m8_1 4   # if the final phase was stopped
JOBS7=/path/jobs RULES7=/path/rules ./run_enum7.sh bern  H7_C7_1_m8_1 32 4
JOBS7=/path/jobs RULES7=/path/rules ./run_enum7.sh neg   H7_C7_1_m8_1 100
# the same four per-TAG stages with TAG H7_C7_1_m8_2 (bern: 64 chunks) and H7_theta_m8_1 (bern: 32 chunks)
./run_enum7.sh jobs H7_theta_m8_1 150 2    # partial rerun, any TAG: compare fresh job files with logs/jobs7_TAG.tsv
```

**Partial rerun.** The job files (and class lists) are not committed. [jobs7_manifest.py](jobs7_manifest.py) wrote logs/jobs7_<TAG>.tsv from the production job directories: one row per job with its leaf count, a digest of its sorted choice-bit lists, and a digest of the whole file without `seconds`. The leaf counts add up to the rule counts: 89,224, 119,674 and 127,420. `jobs` runs enum7_fast.py in a fresh scratch directory for the given seconds and requires every job file it wrote to match its row. A 150 s run matched 295/295 θ job files (2 workers) and 231/231 #1 job files (1 worker). A witness changed by one unit is reported as MISMATCH, with rc 1.

`enum` now runs enum7_fast.py for every TAG. #1 and #2 were enumerated with plain enum_fast.py and never reached the fallback, which is the only place the wrapper differs, so a replay through enum7_fast.py writes the same job files. Every stage except `jobs` is resumable: rerun the same command after a timeout. `bern` never trusts the committed logs. It skips a chunk only if a stamp in $RULES7/bern7_<TAG>_K<chunks>/, written by an earlier `bern` run on the same RULES7 after bern_fast.py exited 0 with `ALL VERIFIED`, records the same sha256, row count and facet spec for rules[i::chunks]. So a fresh RULES7 reruns bern_fast.py on every chunk, and a changed rule list reruns every chunk whose input changed. Every TAG stage exits 1 if enum7_specs.py prints no facet spec. A list of 31,855 empty rules fails all 32 θ chunks with rc 1, and `control` exits 1 if the class lists differ or cycle_sample_std.py fails (t-9215289d12 review). The committed bern logs predate the stamps, so their chunk lines carry no sha256; the bern_fast.py command in them is the same.
