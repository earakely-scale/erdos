# REACH2_CLOSE2 — the 5 items REACH2_CLOSE left [open] (t-0a91a01822)

Part of PRIORITY t-b90d515265, following t-e0d3fbef77 (REACH2_CLOSE.md) and t-ef5c43f6a2 (CHAIN_LEMMA.md).
Scripts and logs are in `reach2_close2/`. Accepted files are imported, not edited. Run from `reach2_close2/` as
`python3 -B` (scripts import `reach2_close/hdd.py`, `census.py`, `reach2_atoms_ckpt.py` by path). `lpsearch.py`
uses numpy/scipy HiGHS **as a search tool only**. Every hit would be rebuilt in exact Fractions from its tight rows and
certified with `census.check_point`. There were no hits. `skel.py`, `shorten.py` and `count_ss.py` use only the stdlib.

## Result: no item decided. All 5 stay [open], with the budgets below.

| item | verdict | methods tried, with measurements |
|---|---|---|
| 25/44 (open_graphs idx 1) | [open] | (i) LP search: 300 seeded objectives, 0 fractional vertices (`lp_1.log`). (ii) Skeleton walk (exact): see below. 41,167 stable sets (`count_ss.log`), projected ≥ 17 CPU-h at the 24/41 rate. (iii) Chain shortening: no shortenable degree-2 pair (`shorten.log`). (iv) Decomposition: no cut vertex and no edge cutset (so no clique cutset, since it is triangle-free). Its 2-cuts are only the neighbour pairs of degree-2 vertices. Measured in turn 1 with a scratch script that was not kept, so this is [open] information, not a committed check |
| 24/41 (idx 4) | [open] | LP search: 300 objectives, 0 fractional (`lp_4.log`). Skeleton walk bounded at 300 s (`skel_4_bounded.*`): see the rate below. 30,268 stable sets. No shortenable pair. Same decomposition picture as 25/44 |
| 30/41 (idx 3) | [open] | LP search: 600 objectives, 0 fractional (`lp_3.log`). 777,000 stable sets, so skeleton or DD runs are out of reach. Converse shortening → 24/35 (3 steps, `short.json` idx 1). LP search there: 900 objectives, 0 fractional (`lps_1.log`). `hdd.py` global DD on 24/35 was killed at 600 s (turn 1, log not kept). An H verdict on 24/35 would not transfer back: the steps are m < 4 |
| 139/153 → 63/77 (idx 8) | [open] | LP search on the REACH2_CLOSE-reduced 63/77 (117 rows, 44 holes): 600 objectives, 0 fractional (`lp_8.log`). Converse shortening of 139/153 → 39/53 (50 steps, 7 odd holes, `short.json` idx 3): 900 objectives, 0 fractional (`lps_3.log`). Global DD on 39/53 was killed at 600 s (turn 1, not kept). Only a NOT verdict on 39/53 would transfer to 139/153 |
| 10/6/final block 8 | [open], not rerun | Not attempted in this task. Its budget is still the one in REACH2_CLOSE.md (two bounded runs, >45 min and 43:00 wall, 1.61 GB peak, both in the final refinement) |

**Totals over the 14 formerly undecided graphs: 8 h-perfect / 1 NOT / 5 [open]**. This is unchanged from REACH2_CLOSE.

The LP searches are **evidence only**. Zero fractional vertices in a few hundred random directions does not prove
integrality. Still, it suggests that the four graph items are h-perfect, so an exact H proof is the likely route, not a certificate.

## SKELETON lemma [paper proof] and `skel.py` [exact computation]

Lemma. Let P = HSTAB(G). P is integral iff, for every stable set S, every edge of P at the vertex 1_S ends at an integral point.
*Proof.* (⇐) The graph of a polytope is connected, and 0 = 1_∅ is a vertex of P. If P had a fractional vertex,
a path in the graph from 0 to it would contain an edge with one integral end 1_S (every integral point of P is a
stable-set vector) and one fractional end. (⇒) is trivial. ∎

`skel.py` checks this exactly. For each S it takes the tangent cone {d : a·d ≤ 0 for rows tight at 1_S}. Free
coordinates are split off. It enumerates the extreme rays of the rest by an integer double description (with the combinatorial
adjacency test), and walks each ray with an exact Fraction ratio test.

Validation: on 19/33 (idx 0, which REACH2_CLOSE proved h-perfect by DD) it returns h-perfect. It checks 3,318 stable sets
and 504,514 edge directions, with maximum reduced cone dimension 19 (`skel_0.log`). That took 426 s wall, 425 s CPU and 19 MB peak RSS (`skel_0.time`).
REACH2_CLOSE's global DD took 16 s on the same graph, so as a stand-alone method the skeleton walk is ~25× slower there.
On 24/41 the bounded run (`skel_4_bounded.*`, rc 124 at 300 s, 22 MB) did not reach its first progress line at 200 sets.
So it runs at more than 1.5 CPU-s per stable set: ≥ 12.6 CPU-h for the 30,268 sets of 24/41 and ≥ 17 CPU-h for the 41,167 of 25/44. **Why it fails here:** the
cost is the pairwise adjacency test in `cone_rays`, run once per stable set. It is not the number of stable sets.

## What would decide them (proposals, not done)

1. Port the skeleton walk (or the global DD) to C. The task requires stdlib Python, so this needs the creator's OK.
   A Python recheck would then cover a random sample of the stable sets.
2. For 30/41 and 139/153: the m = 3 forward chain direction (t-5bc711624e / t-0257279938). If it lands, H transfers
   back through more of the shortening steps, and the graphs to check get smaller.
   Done in REACH2_CLOSE3.md (t-8292440fb2): 30/41 has no m ≥ 3 chain; 139/153 → 57/71; both still [open].
3. Block 8: split the final refinement into checkpointed sub-blocks (`reach2_fast.py` would need a resume point inside
   the final stage. That is an edit of an accepted file, so it belongs in a separate task).

## Reproduce (from `reach2_close2/`, G = ../reach2_close/open_graphs.json)

| command | log | cost |
|---|---|---|
| `python3 -B lpsearch.py $G 1 300`, `... $G 4 300`, `... $G 3 600`, `... $G 8 600 reduce` | `lp_{1,4,3,8}.log` | 2–4 s, ~65 MB each (`lp_*.time`) |
| `python3 -B lpsearch.py short.json I 900` for I = 0..3 | `lps_I.log` | 3–5 s, ~65 MB each |
| `python3 -B shorten.py $G OUT.json 1 3 4 8` (OUT.json equals `short.json` byte for byte) | `shorten.log` | <1 s |
| `python3 -B ../reach2_close/count_ss.py $G` | `count_ss.log` | <1 s |
| `python3 -B skel.py $G 0` | `skel_0.log` (stdout) | `skel_0.time` |
| `timeout 300 python3 -B skel.py $G 4` | `skel_4_bounded.err` (rc 124; progress lines depend on CPU speed) | 300 s |

The lpsearch logs are deterministic: the seeds are `random.Random("lpsearch-IDX")`. The `.time` files are GNU time output
(wall s, peak RSS KB). The host was shared (load ~7 on 4 cores), so the timings are upper-bound-ish.

Block 8 follow-up (t-5507072afd): `block8/BLOCK8.md`. Block 8 now runs in 60 s. It is undecided, with one open atom 41/56; 10/6/final is complete.
