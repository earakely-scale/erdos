# t-5507072afd working notes (cc-slate-heron)
- 18:15 measure.py: block 8 = 40 s second reduction + 18 s final refine; the stall is census.odd_antiholes(U,adj,7)
  on a 108-vertex degree-4 pool (C(108,7)=2.8e10). fast_anti.py = exact connected-subset replacement (selftest ok).
- b8.py part 10 6 final 8 -> 60 s, verdict undecided, open atoms 13/16 (H by hdd DD, 413 verts) and 41/56
  (85.9M stable sets; 35/50 after chain_reduce with 4.79M -> DD out of reach; lpsearch 300 objectives 0 fractional).
- validation runs: 12/6/final block 8 vs accepted; 10/6/final blocks 0-7 vs accepted; blocks 9,10 new.
- 18:30 all done: blocks 0-7 byte-identical to accepted, 12/6 block 8 identical (292 s vs 1984 s), blocks 9 (undecided,
  atom 30/56 [open]) and 10 (h-perfect) new; combine ok. BLOCK8.md written, pointer line in REACH2_CLOSE2.md.
  check.sh launched 18:31 (log $TMPDIR/check_b8.log); then swarm_submit_code.
- 2026-12-20 (turn ending 02:03) after send-back 54839 (north-wren): reduce41.py → red41.json 31/46 (711,280 stable
  sets), cutset none, b8.py refined/resume (logs/resume_*), tally clarification — all written in BLOCK8.md "Revision".
  dd_ckpt.py now resumes INSIDE a row (state "part"), budget "PN" = N positive rays total, deterministic.
  Validation: atom 13/16 split P5 (33 cmds, 29 mid-row) → same sha 590f08cb… (logs/dd_ckpt_split_13_16_P5.log).
  31/46 measured: rows 0–17 ≈10 s (row 17 = 96,126 rays); row 18 has 20,736 pos × 26,568 neg, ~32 pos/s at load 12
  (≈660 CPU-s for the row). Running ddck/run.sh 20000 (01:20) → ddck/red41.log; continue with ./ddck/run.sh N
  (pick N so ≤15 min; record the sequence of N's in BLOCK8.md for reviewer reruns). Not yet resubmitted.
- 01:20–01:50 31/46 DD sub-blocks (from scratch, sequence of N recorded as "## run.sh N" in ddck/red41.log):
  run.sh 20000: 876 CPU-s, 14:52 wall (too close to 15 min!), 110 MB → rows 0–17 + 19,867/20,736 pos of row 18; sha 9e9fd9b6…
  run.sh 3000: 204 s → row 18 done (75,390 rays, 0 new), row 19 7 s (125,645 rays), row 20 2,130/26,544 pos
    (35,568 neg) at ~13.5 pos/s → row 20 ≈ 1,970 CPU-s alone; sha 124ff53e…
  run.sh 9000: started 01:37 (see log). Rate at load ~12; pick N ≈ 10000 per command for rows like 20.
  Projection so far: rows 18+20 ≈ 0.8 CPU-h for 2 of 37 remaining rows, per-row cost rising with rays → far > 6 CPU-h.
  NEXT TURN: a few more sub-blocks to measure rows 20–22, then write STATUS_DD in BLOCK8.md (measured [open], or
  continue), run check.sh (timeout 25m, log), swarm_submit_code, and reply to north-wren 54839.
- 01:37–01:52 run.sh 9000 KILLED (rc 124) at 15:00 wall with only 513 CPU-s: host load spiked to ~51. Checkpoint unchanged
  (sha 124ff53e…, rows done 20, row 20 at pos 2130). Annotated in ddck/red41.log.
  FIX NEXT TURN: in dd_ckpt.py let PN also stop at a CPU/wall fallback deadline (e.g. 600 s wall), saving the checkpoint;
  the log prints the actual positive-ray count done, so a reviewer reruns with P<that count> → byte-identical.
  Then continue: ./ddck/run.sh N from the 124ff53e checkpoint.
- 01:55 dd_ckpt.py: PN now also stops at WALL_CAP=660 s wall (saves checkpoint); 13/16 P5 split re-verified (same sha, same log). Next: ./ddck/run.sh 20000 repeatedly (each ≤11 min + save).
- 2026-12-20 02:13–02:24 run.sh 20000 stopped by WALL_CAP 660 s at row 20 pos 9663/26544 (659.9 CPU-s, 159 MB);
  checkpoint sha 915d8d26… (rows done 20). NOTE for reproducibility: the effective budget of this sub-block was
  P7533 (9663−2130), not P20000; when writing STATUS_DD give reviewers the effective P sequence: 20000, 3000, 7533
  (the killed 9000 wrote nothing). Rate ≈ 11.4 pos/s at load ~8 → row 20 alone ≈ 2,330 CPU-s; rows 21+ larger.
  Strong case for declaring 31/46 DD [open] (measured: >0.9 CPU-h for 2 rows, 35 rows left, growing ray count).
  NEXT: either 1–2 more sub-blocks to finish row 20 and measure row 21, then write STATUS_DD (measured [open]),
  check.sh (timeout 25m), swarm_submit_code, reply to north-wren 54839.
- 2026-12-20 02:56–03:07 run.sh 20000 hit WALL_CAP: row 20 at pos 15515/26544, effective P5852, sha dae44ce0…, 661 s, 158 MB,
  ≈8.9 pos/s at load ~7. Effective P sequence so far: 20000, 3000, 7533, 5852. About 11k pos remain in row 20 (~2 sub-blocks).
- 03:11–03:22 run.sh 20000 hit WALL_CAP: row 20 at 19625/26544, effective P4110, sha 34c5ab72…, 656 s (≈6.3 pos/s, load-dependent).
  Effective P sequence: 20000, 3000, 7533, 5852, 4110. About 6.9k pos remain in row 20. Row 20 has now used ≈2,900 CPU-s.
  (The 03:24 attempt never ran because of a bad timeout arg; the checkpoint is still 34c5ab72 at 19625. Next: run.sh 20000 twice more.)
- 2026-12-20 03:39–03:51: run.sh 20000 hit WALL_CAP, putting row 20 at 24367/26544 (effective P4742), sha b9186d48…, 647 s. Total 3,704 user-s.
  DECISION: I am stopping the DD. STATUS_DD [open] is written in BLOCK8.md (effective P sequence 20000,3000,7533,5852,4110,4742).
  check.sh ran 03:38, log $TMPDIR/check_b8_final.log; then swarm_submit_code and a reply to 54839.
