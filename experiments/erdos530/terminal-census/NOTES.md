# Erdős #530: a census of actual terminal graphs (t-a556ec22f7)

Companion to t-b90d515265 (are the terminal graphs h-perfect?). The earlier census, [upper-marginal-sharp/terminal §5](../upper-marginal-sharp/terminal/NOTES.md), ran the refinement on **random hosts** (uniform n-subsets of an interval). This one runs the chain's own container stages on **Sidon targets** (Singer, Bose–Chowla, random greedy) and refines the containers they produce.

**Result [exact computation, these 16 inputs and 96 terminal graphs].** Every terminal graph is perfect, so h-perfect, and the deletion needed is 0. No odd hole of any length occurs, and no odd antihole or odd wheel either. The only hole found is a single C₄. The maximum degree is ≤ 3, the largest component has 25 vertices, and there are 29 induced claws in all. At the chain's own final level L = ⌈m^{1/8}⌉ = 2 the graphs are matchings. At free L ≥ 5 they are edgeless.

Read this with care: on chain-generated containers at M ≤ 10⁴, the refinement records most of the target and leaves sparse forest-like graphs. It does **not** show that terminal graphs are h-perfect in general. cx-brisk-tern's constructed hosts (same refinement, ordinary thresholds) give W₅ and C̄₇ components ([terminal §3](../upper-marginal-sharp/terminal/NOTES.md), `h_counterexample.py`), and both are certified non-h-perfect by `census.py`'s exact points. Random hosts already give C₅, C₇, C₉ and C₁₁ holes ([terminal §5](../upper-marginal-sharp/terminal/NOTES.md)). So the open point for t-b90d515265 is **reachability**: can a first container of the chain, built from some Sidon target, be a host of that kind? The data here: none of the 16 chain containers is.

## Pipeline (`chain.py`, `run_census.py`)

For each M and each target I ⊆ [M] (`sidon.py`; every set is asserted Sidon):
1. **First reduction** ([upper-slope §1](../upper-slope/NOTES.md)). T is h = ⌈m^{7/8}⌉ points of I (seeded sample). On [M] ∖ T, points are adjacent when their positive difference is a difference of T. While ≥ 4M/h vertices remain, query a maximum-degree vertex (smallest first): "yes" (∈ I) records it and removes it with its neighbours, "no" removes it. C1 = T ∪ recorded ∪ remainder, and I ⊆ C1 is asserted.
2. **Second reduction**: the five-rule refinement of C1 at L1 = ⌈m^{1/4}⌉, answered by I. Its terminal graph G1 on U1 is censused ("second"). The outer container is C2 = F1 ∪ U1.
3. **Final refinement** of C2 at the chain's L = ⌈m^{1/8}⌉ (= 2 for every M here) and at free L = 3, 4, 5, 6 ("final"), as in the earlier census.

The refinement is `fastrefine.refine`, an incremental copy of `refine_sim.refine`: the paper's lexicographic rules with ordinary thresholds L, L, L², L², L³. Quadruple activity is monotone, so active quadruples are kept incrementally. Its end-of-run assertions (I ⊆ F ∪ U, I ∩ U independent and triple-free, Δ < L, the edge-origin lemma (T5)) are the same as refine_sim's. **`validate.py` checks that F (in order), U, E and every edge's origin tag equal refine_sim's** on 72 runs (random hosts, L = 3, 4, 5, empty and greedy Sidon targets). Log: `validate.log`.

Targets: the largest Singer set (p+1 elements mod p²+p+1, p prime) and Bose–Chowla set (p elements mod p²−1) that fit in [M], shifted by +1, plus two random-order greedy Sidon sets (`random.Random(530)`).

Use `python3 -IB run_census.py --target singer 10000` for one input. The other selectors are `bose`, `greedy0` and `greedy1`. `--greedy-draw K` selects zero-based draw K from seed 530. Each run writes a JSON input record to stderr with the draw index (null for structured targets), |I|, h, admissibility, and the first 12 SHA-256 digits of the sorted decimal entries joined by commas without a newline. `--preflight-only` writes these records to stdout and stops before sampling. At M = 40,000, draws 0 and 1 were skipped (100 and 99 points, h = 104). Draws 18 and 60 each had 104 points. The four `census_10000_<target>.log` files include wall time and peak RSS from `/usr/bin/time -v` in comment lines. [Preflight records](preflight.log)

## Census and h-perfection (`census.py`)

Per graph: n, e, Δ, components, induced holes by length (4 up to 13), odd antiholes C̄₇ and C̄₉, odd wheels (an odd hole of length ≥ 5 plus a vertex adjacent to all of it), claws (the line-graph obstruction K₁,₃; the other eight Beineke graphs are not counted), clique-cutset atoms, and the verdict:
- **h-perfect (certified)**: every clique-cutset atom is perfect (no odd hole and no odd antihole, by the strong perfect graph theorem) or is itself an odd hole. STAB of a clique sum is the intersection of the pieces' (Chvátal 1975), and every hole lies in one atom.
- **NOT h-perfect (certified)**: an induced odd wheel W_k or odd antihole C̄_k (k ≥ 7). For each one found, the code builds the fractional point (wheel: rim (k−1)/(2k), hub 1/k; antihole: 1/ω) and checks **exactly in Fractions** that it satisfies every clique and odd-hole inequality of the induced subgraph and beats α_w. h-perfection is closed under induced subgraphs.
- **undecided**: any other atom. None occurred.
- Deletion bounds: lower = vertex-disjoint certified obstructions (a valid bound); upper = greedy vertex deletion until every atom is certified. Both were 0/0 everywhere.

`validate_census.py` checks holes and antiholes against brute force over all vertex subsets on 300 random graphs (5–11 vertices). It also certifies W₅, W₇, W₉, C̄₇ and C̄₉ as non-h-perfect by their exact points, and C₅…C₁₁ as h-perfect.

## Results (`table.md`, logs `census_<M>.log`)

| M | m | h | L1 | \|C1\| | \|C2\| | stage-2 graph G1 (n, e, Δ) | final at chain L = 2 | final L = 3 | L = 4 | L = 5, 6 |
|---:|---:|---:|---:|---|---|---|---|---|---|---|
| 1000 | 31.6 | 21 | 3 | 153–212 | 47–56 | n 26–34, e 10–15, Δ 2 | matchings, e ≤ 5 | Δ 2, e ≤ 11, one C₄ | edgeless | edgeless |
| 2000 | 44.7 | 28 | 3 | 264–317 | 58–75 | n 30–35, e 9–15, Δ 2 | matchings | Δ 2, e ≤ 13 | edgeless | edgeless |
| 4000 | 63.2 | 38 | 3 | 462–465 | 68–98 | n 27–40, e 12–20, Δ 2 | matchings | Δ ≤ 2, e ≤ 12 | edgeless | edgeless |
| 10000 | 100 | 57 | 4 | 629–761 | 108–167 | n 51–76, e 30–49, Δ 3, ≤ 8 claws | matchings | Δ 2, e ≤ 11 | Singer/B–C: Δ 3, e 32–35, ≤ 8 claws; greedy: e 1 | edgeless |

Every row: 0 odd holes, 0 odd antiholes, 0 odd wheels, all atoms perfect, h-perfect, delete 0/0. Totals over the 96 graphs: one induced C₄ and 29 claws, Δ ≤ 3, largest component 25.

Observations [from the data, not proved]:
- The second reduction records most of the target: |F1| is 21–24 of |I| = 24–32 at M = 1000. So the outer container C2 is small (≤ 1.8m) and sparse in additive quadruples (384–673 at M = 1000).
- Structured targets (Singer, Bose–Chowla) give denser graphs than greedy ones at M = 10⁴ (stage 2: e 39–49 vs 30–39; final L = 4: e 32–35 vs 1).
- Final graphs are edgeless once L ≥ 5, because C2 has too few active quadruples to reach the L² pair threshold. The chain's own level ⌈m^{1/8}⌉ stays 2 until M ≥ 2¹⁶ (= 65536), where it becomes 3.

## Limits
- One seeded T per target and one target per family per M; 16 inputs in all. "Does not occur" means "not found in these runs".
- M ≤ 10⁴. M = 10⁴ took 24.6 min wall (4 targets in one process, 1.16 GB max RSS; `time_10000.log`), dominated by the second reduction on |C1| ≈ 700 hosts with up to ~10⁶ additive quadruples. M = 2·10⁴ needs ~4× the quadruples, so it should be split per target, or the quadruple index needs to be streamed.
- Ordinary thresholds only. Under the Lean `Thresholds.final` (L, 2L, 8L², 16L², 1024L³) the refinements stop even earlier ([terminal §3](../upper-marginal-sharp/terminal/NOTES.md)).
- The census does not test adversarial targets, i.e. Sidon targets chosen to make C1 contain a cx-brisk-tern-type host. That is the reachability question for t-b90d515265.

## Reproduce
```
python3 -I validate.py 1 12          # fastrefine == refine_sim, 72 runs, ~4 s
python3 -I validate_census.py        # census self-test, ~10 s
python3 -I run_census.py 1000 > census_1000.log    # smallest case, ~25 s
python3 -I run_census.py 2000 > census_2000.log    # ~1.5 min;  4000: ~6 min;  10000: ~25 min, 1.2 GB
python3 -I summarize.py census_1000.log census_2000.log census_4000.log census_10000.log > table.md
```
Standard library only. Runs assert on any failed check.

## Local search over Sidon targets and first samples (t-a6a1306735)

**[Exact computation] An induced seven-cycle occurs in a chain-generated second-stage terminal graph.** At M = 500 take the following 16-element Sidon target. Its first sample is the whole target, so every first-sample seed gives the same container.

```text
I = T = [8, 21, 25, 45, 61, 103, 182, 223, 257, 271, 316, 326, 370, 402, 476, 482]
```

The first reduction has an empty record and leaves a 140-element container. Its level-3 refinement terminates with 22 vertices and 14 edges. Seven of them form the component

```text
485 — 489 — 493 — 497 — 487 — 491 — 495 — 485
```

Five of its edges have difference 4 and come from the rule-4 yes answer on the target pair (21, 25). The two edges of difference 10 come from the yes answer on (316, 326). The direct `refine_sim.refine` replay used 70,661 initial additive quadruples and 286 refinement steps. Its chordless-cycle test recovered exactly the displayed edges on these vertices. The census certifies the graph as h-perfect, with one odd-hole atom and seven perfect atoms in its nontrivial components. This example answers the reachability question for an imperfect second-stage graph. The general h-perfection question in t-b90d515265 remains open.

All seven vertices survive the final refinement at level 3. Passing from the 140-element first container to the 37-element outer container reduces the initial numbers of additive quadruples containing (21, 25) and (316, 326) from 86 and 59 to 6 and 3. Both fall below the rule-4 threshold of 9. The final graph induces just four edges on the seven vertices, all of difference 6 from the recorded pair (476, 482).

An example with a proper first sample occurs at M = 500, Bose–Chowla restart 1, evaluation 61. Its 18-element target has a 16-element sample. The first reduction records both remaining target elements, 184 and 405. The second stage on the resulting 142-element container produces the induced cycle 439–447–463–471–480–481–473–465–457–439. The reference replay found two rule-4 no edges, (439, 457) and (447, 463), and seven rule-4 yes edges. The full input and certificate are in [the M = 500 log](reach_500.jsonl).

The earlier 96 graphs used one first sample per target. Here a search state is a Sidon target `I` together with the sampled subset `T`. At each of M = 500, 1000 and 2000, the three walks start from the accepted Singer, Bose–Chowla and first seed-530 greedy targets. The first-sample sizes are 16, 21 and 28, respectively. Each walk uses its own search seed, printed in the log. A proposal adds, removes or swaps one target element, or changes the chain seed. An addition checks all new pair sums, including the double. Each evaluation separately asserts the Sidon property of the whole target and checks the predicted sample against the chain's actual `T`. A walk skips any pair `(I,T)` it has already evaluated.

Each proposal runs `chain.stages` and both final refinements through `fastrefine.refine`. In the order given, the score counts edges, induced four-cycles plus four-vertex paths, odd holes of length at least five, odd wheels, and odd antiholes of length at least seven. Each coordinate sums the three graphs (second stage, final at 2, final at 3). The walk accepts a lexicographic improvement or tie, and accepts a lower score with probability 1/8. The JSONL records every new best at its evaluation number and saves every positive witness, including proposals the walk declines. Each hit supplies the full target, `T`, chain seed, stage, census verdict, and the vertices and induced edges of every odd hole.

Here all three second-stage levels are 3. At level 2 the final graph is a matching with possible isolated vertices. At level 3 each component is a path or a cycle since termination forces maximum degree at most 2. A path on $s$ vertices supplies $\max(s-3,0)$ induced copies of $P_4$. A cycle supplies $s$ copies for $s\ge5$ and zero for $s=3,4$. Path and cycle lengths in the logs count vertices, including triangles for the longest cycle. The driver also runs `census.hperfect_report` with the hole length limit set to the entire graph order and cross-checks its cycle counts.

**[Proved from the degree bound]** Every such component is h-perfect, including each odd-cycle component. This holds for every admissible second-stage target and first sample at $M\le 3^8$, since $L_1=\lceil M^{1/8}\rceil\le3$. An odd antihole of order at least 7 needs degree at least 4, requiring $M>4^8$ in that stage. An odd wheel needs a hub of degree at least 5, requiring $M>5^8$. These are necessary conditions for reachability. The chain's own final level is 2 throughout the three searched sizes.

**[Computation]** Each row covers the three restarts at the stated size. Edge count, degree and path/cycle length are maxima of individual graphs. The last three columns count induced subgraphs across all graphs in the row, including candidates that did not improve the score.

| M | Stage | Graphs | Max edges | Max degree | Longest path | Longest cycle | $C_4$ | $P_4$ | Odd-hole length (copies) |
|---:|:---|---:|---:|---:|---:|---:|---:|---:|:---|
| 500 | Second | 768 | 21 | 2 | 14 | 9 | 22 | 2,362 | 5 (10), 7 (1), 9 (1) |
| 500 | Final 2 | 768 | 7 | 1 | 2 | 0 | 0 | 0 | 0 |
| 500 | Final 3 | 768 | 18 | 2 | 12 | 4 | 16 | 820 | 0 |
| 1000 | Second | 384 | 22 | 2 | 14 | 8 | 4 | 1,185 | 5 (3) |
| 1000 | Final 2 | 384 | 9 | 1 | 2 | 0 | 0 | 0 | 0 |
| 1000 | Final 3 | 384 | 20 | 2 | 11 | 4 | 5 | 560 | 0 |
| 2000 | Second | 192 | 23 | 2 | 13 | 7 | 3 | 582 | 5 (1), 7 (1) |
| 2000 | Final 2 | 192 | 8 | 1 | 2 | 0 | 0 | 0 | 0 |
| 2000 | Final 3 | 192 | 22 | 2 | 11 | 3 | 0 | 290 | 0 |

The fixed budgets were 256, 128 and 64 evaluations per restart at M = 500, 1000 and 2000. The three restarts together took 488.62, 594.49 and 764.38 wall seconds at those sizes (30 min 47.49 s total). The 1,344 evaluations comprise nine starting states, 208 additions, 259 removals, 630 swaps and 238 changes of seed alone. Across 4,032 terminal graphs, 17 distinct targets produced second-stage odd holes. At final level 3, an odd hole was **not found within budget** in 1,344 graphs. The longest induced cycle there had four vertices. [M = 500 log](reach_500.jsonl), [M = 1000 log](reach_1000.jsonl), [M = 2000 log](reach_2000.jsonl).

Run the search from this directory. The restart number selects Singer (0), Bose–Chowla (1), or greedy (2). The logged runs used CPython 3.12.3 and its standard library. Search logs omit timings so they can be compared byte for byte.

```sh
python3 -IB reach_search.py 500 --restart 0 > /tmp/reach_500_0.jsonl
rg '"restart":0[,}]' reach_500.jsonl | diff - /tmp/reach_500_0.jsonl
python3 -IB reach_search.py --verify reach_500.jsonl
python3 -IB reach_search.py --verify reach_1000.jsonl
python3 -IB reach_search.py --verify reach_2000.jsonl
```

The same search command with only `M` regenerates all three restarts for that size. The Singer run at M = 500 attains its best score (38, 14, 0, 0, 0) at evaluation 41. Its seven-cycle occurs at evaluation 188 with score (31, 11, 1, 0, 0). The complete Singer and Bose–Chowla restarts at M = 500 both reproduced byte for byte. Verification reconstructs the three graphs for each logged improvement and hit, and checks the saved census and induced edges for every hit.

To obtain the seven edges and their rule origins from the slower reference implementation, run the following from this directory.

```sh
python3 -IB - <<'PY'
import json, random, sys
from pathlib import Path
sys.path.insert(0, str(Path.cwd()))
from chain import first_reduction
from fastrefine import additive_quads
from refine_sim import chordless_cycles, refine
row = next(r for r in map(json.loads, Path("reach_500.jsonl").read_text().splitlines())
           if r["event"] == "hit" and r["restart"] == 0 and r["step"] == 188)
C, T, rec = first_reduction(500, row["target"], 16, random.Random(row["chain_seed"]))
assert T == row["target"] and rec == []
U, adj, F, E, tags, steps, quads, origin = refine(C, T, 3)
H = frozenset([485, 489, 493, 497, 487, 491, 495])
assert H in chordless_cycles(U, adj, 7)
print(sorted((sorted(e), origin[e]) for e in E if e <= H))
for host in (C, set(F) | U):
    quads = additive_quads(host)
    print([sum(a in q and b in q for q in quads) for a, b in [(21, 25), (316, 326)]])
PY
```

For context on Erdős #530, Phal and Gemini prove a strict upper coefficient below 1. Bailleul and Riblet give the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ among the supplied sources, and Park gives a later proof. The reachability calculation uses the accepted container and census implementations described above. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar), [Park](https://doi.org/10.5281/zenodo.24528338).
