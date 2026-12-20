# REACH2_CLOSE3: chain transfer at m ≥ 3 for 30/41 and 139/153 (t-8292440fb2)

Part of PRIORITY t-b90d515265. This is proposal 2 of REACH2_CLOSE2.md. CHAIN_LEMMA_M3B.md (t-0257279938) together with
CHAIN_LEMMA.md gives: **G is h-perfect ⇔ G' is h-perfect** whenever G' shortens by 2 a chain with m ≥ 3 interior
degree-2 vertices and ends s ≠ t [paper proof]. At m = 2 only the converse holds (G h-perfect ⇒ G' h-perfect, when
s ≠ t and st ∉ E) [paper proof, CHAIN_LEMMA.md]; the forward direction fails there (odd-K₄ subdivision).

## Result: neither item decided. Both stay [open], and the m = 3 lemma can no longer help either of them.

| item | G* (all m ≥ 3 steps, H ⇔) | G** (+ m = 2 steps, converse only) | verdict |
|---|---|---|---|
| 30/41 (open_graphs idx 3) | **= 30/41: 0 steps.** No chain has m ≥ 3: the chains have m = 1 (six) and m = 2 (three) | 24/35, 3 steps, all m = 2 | [open] |
| 139/153 (idx 8) | **57/71 after 41 steps**, all with m ≥ 3 (smaller than REACH2_CLOSE's 63/77, which used m ≥ 4 only) | 39/53, 50 steps (the 41 + 9 with m = 2): **h-perfect** [exact computation on clique-cutset pieces + clique sums], but H does not lift over m = 2 | [open] |

**Why 30/41 cannot move.** The lemma shortens a chain only when m ≥ 3. 30/41's chains have m ∈ {1, 2}
(`close3.log`, first line). So G* = G, and every H transfer would have to go through m = 2 steps, where the forward
direction is false in general. An H verdict on 30/41 itself (777,000 stable sets) remains the only H route. A NOT
verdict on 24/35 would transfer back through the converse (CHAIN_LEMMA.md), since all 3 steps have s ≠ t and uv ∉ E.

**Why 139/153 is out of reach for an H verdict.** G* = 57/71 has **273,121,387,390** stable sets (`ss.log`).
A complete DD that proves h-perfection has to list every one of them as a vertex, so no global DD can finish (the
DD bound below stalls at row 16 of 111). A NOT verdict on G* (equivalence) would decide the item. G** = 39/53 turned out to be
h-perfect (below), so it cannot supply a NOT verdict. The searches below found none.

## Step log [exact computation]

`close3.py` lists the maximal chains (s, x₁ … x_m, t) of the current graph and logs every step as
`m=… chain s..t remove x₁,x₂`. Phase 1 shortens any chain with m ≥ 3 and s ≠ t; there were no s = t chains and no
cycles made only of degree-2 vertices. Each step deletes x₁, x₂ and adds s x₃ (or s t when m = 2). The code asserts
that the new edge is not already present and that both ends differ, so G' is simple. Interior vertices have degree 2
by construction. The order does not matter: a step never changes the degree of a chain end, so the m of the other
chains stays the same, and each chain ends with 1 interior vertex (m odd) or 2 (m even). Phase 2 (G** only) shortens
the m = 2 chains with s ≠ t and st ∉ E, which are the converse hypotheses.

- 30/41: 3 steps, all m = 2 (converse only).
- 139/153: m per step in G*: 12, 10, 8, 6, 4, 6, 5, 4, 3, 14, 13, … (41 steps, minimum m = 3, which occurs 3 times; full list in `close3.log`). In phase 2
  there are 9 steps, all m = 2. The original chains have m ∈ {1 (×8), 2 (×3), 5, 6, 10, 11, 12, 12, 13, 14, 14}.
- G** equals REACH2_CLOSE2's `short.json` idx 1 and 3 edge for edge (same vertex and edge lists), so `lps_1.log`
  and `lps_3.log` there apply unchanged.

## Attempts and measured budgets

Host: 4 cores, shared (load average 9–12 during the runs). `.time` files are GNU time output.

| graph | role | attempt | outcome | cost |
|---|---|---|---|---|
| 57/71 (G* of 139/153) | H ⇔ | `lpsearch.py gstar.json 2 900` (67 clique + 44 hole rows) | 900 objectives, 0 certified (`lps_2.log`, byte-identical on rerun) | 5.1 s, 63 MB |
| 57/71 | H ⇔ | global DD `hdd.py gstar.json 2` | stopped at 840 s at row 16/111, 295,952 rays (`try1/dd_2.*`) | 840 s, 215 MB |
| 39/53 (G** of 139/153) | NOT ⇒ | global DD `hdd.py gstar.json 3` | stopped at 840 s at row 22/56, 86,815 rays (`try1/dd_3.*`) | 840 s, 83 MB |
| 24/35 (G** of 30/41) | NOT ⇒ | global DD `hdd.py gstar.json 1`, 3 runs in parallel | stopped at 840 s at row 40/46, 48,822 rays (`try1/dd_1.*`) | 840 s, 33 MB |
| 24/35 | NOT ⇒ | the same, 870 s bound, sharing the host with check.sh | stopped at 870 s, again at row 40/46, 48,822 rays (`dd_1.*`); the last progress line is row 40, so the next row did not finish within the bound | 870 s, 29 MB |
| 39/53 | (H, does not lift) | `cutset.py` then complete DD `hdd.py pieces.json I`, I = 3, 4, 5 (pieces 7/9, 19/24, 17/22) | 24 / 6,043 / 2,499 vertices, 0 fractional, each = stable-set count (`piece_I.log`) | 0.05 s / 5.0 s / 1.4 s wall, 13 / 22 / 17 MB (`piece_I.time`) |
| 24/35, 57/71, 39/53 | rerun check | `ddprefix.py gstar.json I ROWS` (same DD, stopped after a fixed row, no timing in the output), (I, ROWS) = (1, 34), (2, 14), (3, 20), the 3 run in parallel | `pre_I.log`; lines 2 … ROWS+2 equal the first ROWS+1 lines of `try1/dd_I.err` (and of `dd_1.err`) | 5:32 / 3:30 / 4:09 wall, 22 / 150 / 40 MB (`pre_I.time`) |
| all four | size | `ss.py gstar.json` (stable-set count, exact) | 777,000 / 43,263 / 273,121,387,390 / 43,930,796 (`ss.log`) | < 2 s |

**Clique-cutset decomposition** (`cutset.py` → `cutset.log`, `pieces.json`; thanks to cx-north-wren, who found
it in review). 30/41, 24/35 and 57/71 have no clique cutset of size ≤ 2 (no cut vertex, no separating edge), so
they cannot be split this way. 39/53 splits on the edge {491, 492} into induced pieces 24/32 and 17/22, and the 24/32
piece splits on the edge {558, 559} into 7/9 and 19/24. Each split keeps the separator in every piece. Complete DDs
(`hdd.py pieces.json 3|4|5`) on 7/9, 19/24 and 17/22 give 24, 6,043 and 2,499 vertices, all integral, each equal to
the piece's stable-set count [exact computation]. So **39/53 is h-perfect** by clique sums (SINGLE_PAIR.md "Clique
sums" [paper proof]). That verdict cannot be lifted to 139/153, because the 9 steps from G* = 57/71 to 39/53 have
m = 2 and only the converse holds there. It does rule out G** as a NOT source: a NOT verdict for 139/153 now has to
come from G* = 57/71 itself, or from one of the graphs between G* and G** (each of those is a converse-only target).

## What remains

- 30/41: an H verdict needs a DD or skeleton walk over 777,000 stable sets on 30/41 itself, which is out of reach
  for the stdlib Python DD (REACH2_CLOSE2 proposal 1: a C port). A NOT verdict could come from 24/35: its DD reaches
  row 40 of 46 within 14 minutes (twice) and then stalls on row 41, so it is the closest of all, but it does not fit
  the 15-minute bound in Python.
- 139/153: G* has 2.7·10¹¹ stable sets, so H can only come from a paper argument (for example a decomposition
  theorem for this structure), not from enumeration. NOT could come from 57/71 (39/53 is h-perfect, so not from there).

## Reproduce (from `reach2_close3/`)

| command | output |
|---|---|
| `python3 -B close3.py ../reach2_close/open_graphs.json gstar.json` | stdout = `close3.log`, `gstar.json` (byte-identical on rerun, < 1 s) |
| `python3 -B ss.py gstar.json` | `ss.log` (< 2 s) |
| `python3 -B ../reach2_close2/lpsearch.py gstar.json 2 900` | `lps_2.log` (seeded, deterministic) |
| `timeout 840 python3 -B ../reach2_close/hdd.py gstar.json I > dd_I.log 2> dd_I.err` for I = 1, 2, 3 | `try1/dd_I.*`; I = 1 again with `timeout 870` → `dd_1.*` (rc 124; how far the progress lines get depends on CPU speed, so compare these with the fixed-row `ddprefix.py` runs below) |
| `python3 -B cutset.py gstar.json pieces.json > cutset.log` | `cutset.log`, `pieces.json` (< 1 s) |
| `python3 -B ../reach2_close/hdd.py pieces.json I > piece_I.log` for I = 3, 4, 5 | `piece_I.log` (byte-identical, < 10 s each; stderr has a CPU-time line) |
| `python3 -B ddprefix.py gstar.json I ROWS > pre_I.log` for (I, ROWS) = (1, 34), (2, 14), (3, 20) | `pre_I.log`, byte-identical on every host (< 6 min each here). Check against the timed runs: `cmp <(sed -n "2,$((ROWS+2))p" pre_I.log) <(head -n $((ROWS+1)) try1/dd_I.err)` and `cmp <(head -1 pre_I.log) try1/dd_I.log` |

gstar.json order: 0 = 30/41 G* (= G), 1 = 24/35 G**, 2 = 57/71 G*, 3 = 39/53 G**.
