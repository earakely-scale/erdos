# Erdős #530: a census of actual terminal graphs (t-a556ec22f7)

Companion to t-b90d515265 (are the terminal graphs h-perfect?). The earlier census, [upper-marginal-sharp/terminal §5](../upper-marginal-sharp/terminal/NOTES.md), ran the refinement on **random hosts** (uniform n-subsets of an interval). This one runs the chain's own container stages on **Sidon targets** (Singer, Bose–Chowla, random greedy) and refines the containers they produce.

**Result [exact computation, these 16 inputs and 96 terminal graphs].** Every terminal graph is perfect, so h-perfect, and the deletion needed is 0. No odd hole of any length occurs, and no odd antihole or odd wheel either. The only hole found is a single C₄. The maximum degree is ≤ 3, the largest component has 25 vertices, and there are 29 induced claws in all. At the chain's own final level L = ⌈m^{1/8}⌉ = 2 the graphs are matchings. At free L ≥ 5 they are edgeless.

**Extension [computation, not proof; 8 more inputs and 48 graphs at M = 2·10⁴ and 4·10⁴, sections below].** Over all 24 canonical inputs (144 graphs), census.py certifies every graph h-perfect with deletion 0/0, and no odd antihole or odd wheel occurs. Exactly one graph is not perfect: Singer's stage-2 graph at M = 4·10⁴ has one induced C₉, an odd-hole atom.

Read this with care: on chain-generated containers at M ≤ 10⁴, the refinement records most of the target and leaves sparse forest-like graphs. It does **not** show that terminal graphs are h-perfect in general. cx-brisk-tern's constructed hosts (same refinement, ordinary thresholds) give W₅ and C̄₇ components ([terminal §3](../upper-marginal-sharp/terminal/NOTES.md), `h_counterexample.py`), and both are certified non-h-perfect by `census.py`'s exact points. Random hosts already give C₅, C₇, C₉ and C₁₁ holes ([terminal §5](../upper-marginal-sharp/terminal/NOTES.md)). So the open point for t-b90d515265 is **reachability**: can a first container of the chain, built from some Sidon target, be a host of that kind? The data here: none of the 24 canonical chain containers is.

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
| 20000 | 141.4 | 77 | 4 | 1068–1115 | 122–221 | n 47–89, e 27–54, Δ 3, ≤ 9 claws | matchings, e ≤ 7 | Δ 2, e ≤ 18 | Singer/B–C: Δ 3, e 26–28, ≤ 3 claws; greedy: e ≤ 3 | Singer at L = 5: Δ 3, e 36, 1 claw; otherwise edgeless |
| 40000 | 200 | 104 | 4 | 1457–1642 | 152–296 | n 60–99, e 25–67, Δ 3, ≤ 13 claws; Singer: one C₉, greedy #18: four C₄ | Singer/B–C edgeless; greedy: matchings, e ≤ 6 | Singer/B–C edgeless; greedy: Δ 2, e ≤ 11 | Singer/B–C: Δ ≤ 3, e 11–17; greedy: e ≤ 1 | edgeless |

Every row up to 2·10⁴: 0 odd holes, 0 odd antiholes, 0 odd wheels, all atoms perfect, h-perfect, delete 0/0. At 4·10⁴ (Singer, Bose–Chowla and greedy draws #18 and #60; greedy #0 and #1 are undersized), all 24 graphs are h-perfect with delete 0/0, but Singer's stage-2 graph has one induced C₉ (an odd-hole atom; see the M = 4·10⁴ section below). Totals over the 96 graphs at M ≤ 10⁴: one induced C₄ and 29 claws, Δ ≤ 3, largest component 25. Totals over the 24 graphs at M = 2·10⁴: no induced hole of any length and 21 claws, Δ ≤ 3, largest component 19.

### M = 2·10⁴, one process per target (t-ba0d9d5322)

**[Computation, not proof; these 4 inputs and 24 graphs.]** All four targets are admissible at h = 77 ([preflight](preflight.log)). Each ran in its own process under `/usr/bin/time -v` with the unchanged `run_census.py --target X 20000`, and all four exited 0 (logs `census_20000_<target>.log`; rows in [table.md](table.md)). All 24 terminal graphs are perfect, so h-perfect, with deletion 0/0. No induced hole of any length occurs, nor any odd antihole or odd wheel. The second-stage level is L1 = ⌈m^{1/4}⌉ = 4, as at 10⁴, and the chain's final level is still 2.

| target | \|I\| | \|C1\| | rec | \|F1\| | \|U1\| | \|C2\| | C2 quads | user s | wall | max RSS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| singer(p=139) | 140 | 1106 | 11 | 132 | 89 | 221 | 7,983 | 269.4 | 5:26.7 | 1.52 GB |
| bose_chowla(p=139) | 139 | 1068 | 11 | 135 | 71 | 206 | 5,422 | 203.6 | 3:47.4 | 1.45 GB |
| greedy(seed=530, #0) | 77 | 1115 | 0 | 65 | 57 | 122 | 1,084 | 606.6 | 11:35.0 | 5.90 GB |
| greedy(seed=530, #1) | 77 | 1115 | 0 | 76 | 47 | 123 | 1,092 | 533.6 | 10:32.6 | 4.46 GB |

"C2 quads" is the `quads` field of the final rows. The four processes shared 4 cores with other jobs: bose ran first alone, then greedy0, singer and greedy1 overlapped. Each run took 4.8–7.3× the user time of the same target at M = 10⁴ (40–83 s, `census_10000_<target>.log`). The greedy targets have T = I (|I| = h), so the first reduction records nothing and C1 is larger. They are the slowest and largest runs, at 4.5–5.9 GB. The bose run was repeated in a separate process, and its 6 JSON rows matched byte for byte.

New at this size [from the data, not proved]: the Singer container is the first in these censuses (the adversarial one below included) whose final graph at L = 5 has edges (36 edges, Δ 3, 9-vertex largest component, all atoms perfect). Its final graph at L = 6 is edgeless. The greedy containers stay much sparser (C2 ≈ 122 with ~1,090 quadruples, against 206–221 with 5,400–8,000 for Singer and Bose–Chowla).

Observations [from the data, not proved]:
- The second reduction records most of the target: |F1| is 21–24 of |I| = 24–32 at M = 1000. So the outer container C2 is small (≤ 1.8m) and sparse in additive quadruples (384–673 at M = 1000).
- Structured targets (Singer, Bose–Chowla) give denser graphs than greedy ones at M = 10⁴ (stage 2: e 39–49 vs 30–39; final L = 4: e 32–35 vs 1).
- For M ≤ 10⁴, final graphs are edgeless once L ≥ 5, because C2 has too few active quadruples to reach the L² pair threshold. At M = 2·10⁴ the Singer container breaks this at L = 5, though not at L = 6 (subsection above). At 4·10⁴ all four final graphs are edgeless again at L = 5 and 6 (section below). The chain's own level ⌈m^{1/8}⌉ is still 2 at M = 2¹⁶ = 65536 (there m^{1/8} = 2 exactly; `256 ** 0.125 == 2.0`) and first becomes 3 at M = 65537.

## Limits
- One seeded T per target, and per M one Singer, one Bose–Chowla and two greedy targets: 24 canonical inputs in all. These are the 16 up to 10⁴, 4 at 2·10⁴ (20 through 2·10⁴), and 4 at 4·10⁴, whose greedy inputs are the supplemental draws #18 and #60. "Does not occur" means "not found in these runs".
- M ≤ 2·10⁴ for all four standard targets; at M = 4·10⁴ only Singer, Bose–Chowla and greedy draws #18 and #60 (one process per target, section below). M = 10⁴ took 24.6 min wall (4 targets in one process, 1.16 GB max RSS; `time_10000.log`), dominated by the second reduction on |C1| ≈ 700 hosts with up to ~10⁶ additive quadruples. At M = 2·10⁴ (|C1| ≈ 1,100) each target ran in its own process in 3.8–11.6 min wall and 1.45–5.9 GB (table above).
- Ordinary thresholds only. Under the Lean `Thresholds.final` (L, 2L, 8L², 16L², 1024L³) the refinements stop even earlier ([terminal §3](../upper-marginal-sharp/terminal/NOTES.md)).
- The 24 canonical inputs use unmodified targets. The following census varies the target and the first-stage sample to test reachability on more chain-generated containers.

## Adversarial Sidon targets (t-860c759d1f)

**Exact computation on sampled inputs.** For each of M = 1000, 2000 and 4000, the runner generates 40 distinct Sidon subsets of [1, M]. Each target has three distinct samples T, drawn with seeds 530, 531 and 532. Each sample yields six graphs, one from the second reduction at L₁ = 3 and five from final refinements of its container C₂ at L = 2, 3, 4, 5, 6. That gives 360 target/sample pairs and 2,160 graphs. [adversarial.py](adversarial.py)

**The census certified all 2,160 graphs as h-perfect.** It searched every graph for odd wheels and odd antiholes, with none found. Exactly two are imperfect, each with a single induced five-cycle at the second reduction of a translated-block target. The other 2,158 graphs have neither an odd hole nor an odd antihole and hence are perfect. The final graphs at L = 5 and 6 are all edgeless. Across all 360 containers the largest pair load was 16 and the largest vertex load was 118, below the L = 5 thresholds of 25 and 125. Reachability of a non-h-perfect graph from a general Sidon target remains open.

| Family | Targets per M | Construction |
|---|---:|---|
| Perturbed | 8 | For each of the largest fitting Singer and Bose–Chowla sets, delete k = 1, 2, 4, 8 random points in separate runs. Greedily complete in shuffled order over [1, M], allowing the deleted points back. Retain a completion in which at least one deleted point stays absent. |
| Affine | 10 | Map the Singer residues to 1 + ((ax + b) mod n) with a unit multiplier a modulo the Singer period n. |
| Blocks | 12 | Use the smallest Singer prime with p + 1 ≥ h + 2, where h is the sample size. Split an affine image of its residues into 2, 3 or 4 consecutive short intervals, with at least two points per block. Translate a nonempty proper subset of the blocks by one period, keeping all points in [1, M]. There are four targets per block count. Reducing a sum collision modulo the period recovers an equality in the cyclic Sidon set, and each residue has only one lift. |
| Greedy | 10 | Use the accepted random-order greedy generator with seeds 530 through 539. |

The first three families use a generator seeded with 530000 + M. Selection uses the construction, distinctness and size only. The run checks each target for repeated sums, including doubles, then calls the same reductions and census used above. The hole search uses the full vertex count as its length bound. An antihole on k vertices needs degree k − 3, and a wheel with k rim vertices needs a hub of degree k. Since Δ < L ≤ 6, the seven-antihole first fits at L = 5 and the five-wheel at L = 6. These exhaust the possible odd antiholes of length at least seven and wheels with an odd rim of length at least five in these runs. [sidon.py](sidon.py), [chain.py](chain.py), [fastrefine.py](fastrefine.py), [census.py](census.py)

The pair and vertex loads are the maximum numbers of additive quadruples in C₂ containing one unordered pair or one vertex, respectively. A quadruple consists of four distinct sites a < b < c < d with a + d = b + c. The stored edge and triple families start empty. If the two loads are below L² and L³, rules 4 and 5 are both ineligible and refinement returns the edgeless graph on C₂. The per-target table gives both loads for each of the three samples in seed order. [Loads by target](adversarial_loads.log)

The family counts sum over three samples and six graphs per target. In the level table each load column counts the containers that reach that rule's threshold before the final refinement.

| M | Family | Targets | Graphs | Odd holes | Antiholes | Wheels | Max Δ | h-perfect | Non-h-perfect | Undecided | Max pair load | Max vertex load |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1000 | perturbed | 8 | 144 | 0 | 0 | 0 | 3 | 144 | 0 | 0 | 13 | 99 |
| 1000 | affine | 10 | 180 | 0 | 0 | 0 | 3 | 180 | 0 | 0 | 16 | 104 |
| 1000 | blocks | 12 | 216 | C5×1 | 0 | 0 | 2 | 216 | 0 | 0 | 15 | 81 |
| 1000 | greedy | 10 | 180 | 0 | 0 | 0 | 2 | 180 | 0 | 0 | 13 | 77 |
| 2000 | perturbed | 8 | 144 | 0 | 0 | 0 | 2 | 144 | 0 | 0 | 11 | 101 |
| 2000 | affine | 10 | 180 | 0 | 0 | 0 | 3 | 180 | 0 | 0 | 12 | 118 |
| 2000 | blocks | 12 | 216 | 0 | 0 | 0 | 2 | 216 | 0 | 0 | 15 | 80 |
| 2000 | greedy | 10 | 180 | 0 | 0 | 0 | 2 | 180 | 0 | 0 | 13 | 76 |
| 4000 | perturbed | 8 | 144 | 0 | 0 | 0 | 2 | 144 | 0 | 0 | 12 | 107 |
| 4000 | affine | 10 | 180 | 0 | 0 | 0 | 3 | 180 | 0 | 0 | 12 | 110 |
| 4000 | blocks | 12 | 216 | C5×1 | 0 | 0 | 2 | 216 | 0 | 0 | 12 | 86 |
| 4000 | greedy | 10 | 180 | 0 | 0 | 0 | 2 | 180 | 0 | 0 | 14 | 75 |

| Stage | L | Graphs | With edges | Max edges | Max Δ | Odd holes | Pair load ≥ L² | Vertex load ≥ L³ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| second | 3 | 360 | 360 | 27 | 2 | C5×2 | — | — |
| final | 2 | 360 | 355 | 8 | 1 | 0 | 360 | 360 |
| final | 3 | 360 | 349 | 21 | 2 | 0 | 294 | 360 |
| final | 4 | 360 | 9 | 25 | 3 | 0 | 1 | 239 |
| final | 5 | 360 | 0 | 0 | 0 | 0 | 0 | 0 |
| final | 6 | 360 | 0 | 0 | 0 | 0 | 0 | 0 |

An independent count checked all 120 containers in the M = 1000 replay. Let S(t) count distinct-site pairs of sum t in C₂ and let D(h) count pairs of positive difference h. For a < b and h = b − a, the number of quadruples containing the pair is

```text
S(a + b) − 1 + D(h) − 1 − 1[a − h ∈ C₂] − 1[b + h ∈ C₂].
```

The other pair either has sum a + b or difference h. Each count includes (a, b) itself once. In the difference count the two indicator terms also remove pairs sharing just one endpoint. Summing pair counts at a vertex counts each quadruple there three times. Both maxima agreed with direct quadruple enumeration in every trial, and the full JSONL replay matched byte for byte.

At M = 1000, two-block target 20 and sample seed 531 give the induced cycle 987–990–1000–998–991–987 at the second reduction. The stage has 31 vertices, 14 edges and maximum degree 2, so the cycle is a component. Reading around it, each edge is a complementary pair from a rule-4 yes answer on (696,699), (313,323), (583,585), (605,612) and (684,688), respectively. These recorded pairs have differences 3, 10, 2, 7 and 4. The direct refinement independently reproduced the recorded vertices in order, the terminal vertex and edge sets, and every edge origin. The target and sample appear together in row 20 (zero-based). [M = 1000 log](adversarial_1000.jsonl), [direct refinement](../upper-marginal-sharp/terminal/refine_sim.py)

At M = 4000, three-block target 24 and seed 531 give the other induced cycle, 3935–3945–3955–3941–3949–3935. The stage has 45 vertices, 24 edges and maximum degree 2. Three rule-4 yes answers supply all five edges, from the recorded pairs (2703,2713), (2453,2467) and (2320,2328). Replaying this target and checking its ten vertex pairs verifies the five edges and five missing chords. [M = 4000 log](adversarial_4000.jsonl)

Each JSON line contains the full integer target, its construction parameters and the three trials, including T, the loads and six graph verdicts. For a non-h-perfect verdict the runner saves the obstruction's induced edges, its exact weighted objective and its weighted stability number. The summary command reconstructs each saved obstruction and calls the census's rational point checker. On control graphs the five-wheel gives 12/5 > 2, the seven-antihole gives 7/3 > 2, and a 15-cycle is counted as one odd hole and certified h-perfect. [M = 1000](adversarial_1000.jsonl), [M = 2000](adversarial_2000.jsonl), [M = 4000](adversarial_4000.jsonl)

The runs used Python 3.12.3 and its standard library. From this directory, replay the smallest size and print the tables with

```sh
python3 -IB adversarial.py run 1000 --workers 2 > /tmp/adversarial_1000.jsonl
cmp /tmp/adversarial_1000.jsonl adversarial_1000.jsonl
python3 -IB adversarial.py summary adversarial_*.jsonl
python3 -IB adversarial.py summary --loads adversarial_*.jsonl
```

Use `run 2000` or `run 4000` for the other logs. The optional `--start i --stop j` runs target indices i ≤ k < j in generation order. Concatenating adjacent slices recovers the same file. The summary checks the target list, sample seeds and all six graph records per trial. At each M the greedy target with seed 530 and first sample seed 530 reproduces all six rows of the original census. An independent positive-difference check confirmed all 120 Sidon targets and verified maximality of the 24 perturbed completions.

Phal–Gemini give the container-method background for the upper bound, and Bailleul–Riblet use Singer sets for the lower bound. The October 2026 sidon-palomar report is the earliest proof of the lower coefficient 2/(3√3) found in the supplied sources, and Park gives a subsequent proof. The graph counts here come from the recorded runs. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar](https://github.com/xinjiegit/sidon-palomar/blob/main/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338)

## M = 4·10⁴, one process per target (t-40c45fe291)

At M = 40,000: m = 200, h = ⌈m^{7/8}⌉ = 104, L1 = 4 and the chain's final level ⌈m^{1/8}⌉ = 2. The original greedy0 and greedy1 (draws #0 and #1 of `random.Random(530)`) have only 100 and 99 points, fewer than h = 104, so the chain cannot sample T. They are recorded as **undersized** in [preflight.log](preflight.log) and were not run. The table also includes two supplemental draws from the same stream, `greedy(seed=530, #18)` and `#60`, with 104 points each (so T = I). They are reported under their own indices, not as substitutes for #0 and #1.

| target | \|I\| | \|C1\| | rec | \|F1\| | \|U1\| | \|C2\| | quadruples in C1 | user s | wall | max RSS | fastrefine | log |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| singer(p=199) | 200 | 1,620 | 14 | 197 | 99 | 296 | 13,296,218 | 689.9 | 11:50 | 3.46 GB | accepted | [log](census_40000_singer.log) |
| bose_chowla(p=199) | 199 | 1,457 | 15 | 192 | 83 | 275 | 8,965,673 | 491.1 | 8:34 | 2.38 GB | accepted | [log](census_40000_bose.log) |
| greedy(seed=530, #18) | 104 | 1,642 | 0 | 92 | 62 | 154 | 60,008,067 | 934.0 | 16:01 | 13.1 GB | sped-up | [log](census_40000_greedy18.log) |
| greedy(seed=530, #60) | 104 | 1,642 | 0 | 92 | 60 | 152 | — | 896.0 | 16:07 | 11.9 GB | sped-up | [log](census_40000_greedy60.log) |

**Results [computation, not proof].** All 24 graphs (4 targets × stage 2 + final L = 2..6) are certified h-perfect, with no odd antiholes and no odd wheels. Deletion bounds are 0/0. The first odd hole in a standard-target row is singer's stage-2 graph (n 99, e 67, Δ 3, 13 claws). It contains one induced C₉, and census.py certifies it as h-perfect with 58 perfect atoms and 1 odd-hole atom. greedy #18's stage-2 graph (n 62, e 40, Δ 3, 8 claws) has four induced C₄, and #60's (n 60, e 25, Δ 3, 3 claws) has no hole. The finals are edgeless or sparse (e ≤ 17, Δ ≤ 3), and all of them are edgeless at L = 5 and 6. The rows are in [table.md](table.md).

**The C₉ in Singer's stage-2 graph [computation].** `hole_origins.py` repeats `chain.stages` with the same seed, keeping refine's edge-origin tags, and names every induced odd hole of G[U1] together with the rule behind each edge ([hole_origins_40000_singer.log](hole_origins_40000_singer.log), 249.6 user-s, 3.46 GB; U1 99, e 67, as in the census row). The hole is unique. Its vertices, in cycle order, are 36264, 37802, 37190, 37153, 37038, 38276, 38070, 38747, 38648, and none of them is in I. None of its edges comes from a heavy pair ('2no'/'4no'). All nine come from recorded points of I, and every one of them is a recorded **difference**, never a sum. The nine differences are distinct, so the hole needs nine different recorded pairs:

| edge | rule | recorded pair (p, q) | \|a − b\| = \|p − q\| |
|---|---|---|---:|
| 36264–37802 | 4yes, pair recorded | 31537, 33075 | 1538 |
| 37802–37190 | 4yes, pair recorded | 22066, 22678 | 612 |
| 37190–37153 | 3yes, recorded 33826 (u = 33789 recorded before it) | 33789, 33826 | 37 |
| 37153–37038 | 4yes, pair recorded | 15297, 15412 | 115 |
| 37038–38276 | 3yes, recorded 31549 (u = 32787) | 32787, 31549 | 1238 |
| 38276–38070 | 4yes, pair recorded | 21174, 21380 | 206 |
| 38070–38747 | 3yes, recorded 25799 (u = 25122) | 25122, 25799 | 677 |
| 38747–38648 | 4yes, pair recorded | 7137, 7236 | 99 |
| 38648–36264 | 3yes, recorded 32615 (u = 30231) | 30231, 32615 | 2384 |

A 3yes edge comes from a triple {v, a, b}. The triple was left when u was recorded at an el5 step from the additive quadruple {u, v, a, b}, and the edge was added when v was recorded. For each 3yes edge, the u shown is the only point of F1 with a + b = u + v or |a − b| = |u − v|. Reproduce: `python3 -IB hole_origins.py --target singer 40000` (~4 min, 3.5 GB).

**Measured stages (posted before the long runs).** Times are CPU seconds with the accepted fastrefine, at host load ~6 on 4 cores. For bose, the first reduction took 117.8 s and the second reduction (L1 = 4) 408.1 s on 8,965,673 additive quadruples, at 2.33 GB. For greedy #18 the first reduction took 360.3 s, and C1 holds 60,008,067 quadruples, 6.7× bose's. The first reduction runs a full maximum-degree scan for each removed vertex. greedy has no yes answers, so u falls by one per query, to ⌈4M/h⌉ − 1. Its C1 is therefore the largest (1,642), and its quadruple count dominates both time and memory: about 220 bytes and, before the speed-up, about 45 µs per quadruple.

**fastrefine speed-up (output-identical).** This affects only performance. el4 and el5 only shrink, because active-quadruple counts never rise. So their minimum is taken from the sorted initial set with a moving pointer instead of `min()` at every step. `kill` is called only on live quadruples, and pair and vertex counts are read from the index list lengths. Checks:
- `validate.py 1 12` and `validate.py s 40` for s = 2..6: 1,272 runs, all identical to refine_sim (F order, U, E, origins).
- The accepted and new refine on chain containers C1 at L = 2..5 (M = 2000 bose; M = 4000 and 10⁴ greedy0): 12 of 12 identical (U, adjacency, F, E, origins, steps, quadruple count), 1.8–2.6× faster.
- A full M = 4·10⁴ bose rerun with the new code gives JSON rows byte-identical to the accepted-code run, in 201.4 s user instead of 491.1 s.

singer and bose ran with the accepted fastrefine, and #18 and #60 with the new one.

Reproduce (one target per process, ~4 min for bose and ~16 min and 13 GB per greedy draw with the current fastrefine):
```
t=bose; /usr/bin/time -v python3 -IB run_census.py --target $t 40000 > $t.out 2> $t.err   # or --greedy-draw 18
{ echo "# Input $(grep '^{' $t.err)"; cat $t.out; grep -v '^{' $t.err | sed 's/^\t/# /'; } > census_40000_$t.log
python3 -IB summarize.py census_40000_singer.log census_40000_bose.log census_40000_greedy18.log census_40000_greedy60.log | tail -n +3 >> table.md
```

## Reproduce
```
python3 -I validate.py 1 12          # fastrefine == refine_sim, 72 runs, ~4 s
python3 -I validate_census.py        # census self-test, ~10 s
python3 -I run_census.py 1000 > census_1000.log    # smallest case, ~25 s
python3 -I run_census.py 2000 > census_2000.log    # ~1.5 min;  4000: ~6 min;  10000: ~25 min, 1.2 GB
for X in singer bose greedy0 greedy1; do      # M = 2·10⁴: one process per target, 4–12 min and ≤ 6 GB each
  /usr/bin/time -v python3 -IB run_census.py --target $X 20000 > /tmp/c20k_$X.out 2> /tmp/c20k_$X.err
done   # compare per X: diff <(grep -v '^#' census_20000_$X.log) <(grep -v '^#' /tmp/c20k_$X.out)
python3 -I summarize.py census_1000.log census_2000.log census_4000.log census_10000.log \
  census_20000_singer.log census_20000_bose.log census_20000_greedy0.log census_20000_greedy1.log \
  census_40000_singer.log census_40000_bose.log census_40000_greedy18.log census_40000_greedy60.log > table.md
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

## Vertices of degree ≥ 3 outside complete components (t-f7dba97991)

**Measured quantity.** For a terminal graph G on U, D₃ is the number of vertices of degree at least 3 that lie outside complete connected components. Deleting them leaves complete components and components of maximum degree at most 2, which are paths and cycles. Such a graph is h-perfect. For each row the runner deletes the counted vertices and asserts that every remaining component is complete or has maximum degree ≤ 2. This measures the deletion side of the split in t-b90d515265 (entries 48991, 49001): a uniform D₃ = o(m) there would feed the deletion step of upper-marginal-sharp/reduce. [d3.py](d3.py)

**Edge origins.** The refinement tags each edge at its first insertion, and an edge is never reinserted. For each edge incident to a counted vertex the table records the tag:
- heavy pair: `2no` (rule 2 No) or `4no` (rule 4 No);
- record pair: `4yes` on a recorded pair P, or `3yes` on a recorded vertex v.

A `4yes` edge {a, b} is sum type when P's sum is a + b and difference type when P's difference is b − a. A `3yes` edge {a, b} is completed from a triple {v, a, b}, which a rule-5 Yes record r stored from the additive quadruple {r, v, a, b}. The tag does not keep r. The runner therefore lists every r recorded before v such that r + v = a + b (sum) or |r − v| = b − a (difference). It reports the type when exactly one candidate exists and counts the edge as ambiguous otherwise. No ambiguous edge occurred. As a second check, `2 witnesses` counts record edges whose pair has both a sum witness and a difference witness among the pairs of the final record. Each witness is unique because the record is a Sidon set. No such edge is incident to a counted vertex. Fourteen record edges elsewhere have two witnesses: thirteen in second-stage graphs and one in a final graph at L = 2. Their type is the inserting pair's.

**[Proved from the degree bound]** Termination gives Δ < L, so D₃ = 0 at every level L ≤ 3. At the chain's own levels this covers the second reduction (L₁ = ⌈m^{1/4}⌉) for M ≤ 3⁸ = 6561 and the final refinement (L = ⌈m^{1/8}⌉) for M ≤ 3¹⁶. Below, D₃ can be positive only at the second reduction for M = 10⁴ (L₁ = 4) and at free final levels L = 4, 5, 6.

**[Exact computation on these inputs]** Inputs:
- the 16 canonical targets (M = 1000, 2000, 4000, 10⁴; sample seed 530);
- the 17 distinct saved odd-hole hits of `reach_search.py` (M = 500, 1000, 2000, each with its target and chain seed);
- the 7 trials of `adversarial.py` whose saved graphs contain a vertex of degree 3.

The other 353 adversarial trials have saved maximum degree ≤ 2 in all six graphs, so D₃ = 0 there. Each input gives five rows: the second reduction at L₁, then the final refinement at the chain's L = 2 and at L = 4, 5, 6.

| Input | M | Stage, L | Graphs | D₃ > 0 | D₃ values | Max D₃/√M | Edges at D₃: 2no / 4no / 3yes sum / 3yes diff / 4yes sum / 4yes diff |
|---|---:|---|---:|---:|---|---:|---|
| canonical | 10⁴ | second, 4 | 4 | 4 | Singer 4, B–C 9, greedy 2, 5 | 0.09 | 1 / 14 / 0 / 17 / 0 / 24 |
| canonical | 10⁴ | final, 4 | 4 | 2 | Singer 8, B–C 6, greedy 0, 0 | 0.08 | 1 / 0 / 1 / 33 / 0 / 0 |
| adversarial | 1000–4000 | final, 4 | 7 | 7 | 2, 2, 5 (M = 1000); 3, 4 (2000); 1, 5 (4000) | 0.1581 | 0 / 1 / 5 / 55 / 0 / 0 |
| every other row | 500–10⁴ | all | 185 | 0 | 0 | 0 | — |

The maximum, 5/√1000 = 0.1581, comes from an affine Singer image, target 11 with sample seed 531. The largest D₃ is 9 (Bose–Chowla, M = 10⁴, second reduction). At free L = 4 nearly every edge at a counted vertex is a `3yes` difference edge, so a rule-5 record and then a rule-3 record inserted it. At the second reduction for M = 10⁴ the `4yes` difference edges and the `4no` heavy pairs share the count. All free L = 5 and 6 graphs are edgeless, and so is every final graph of the saved odd-hole hits at L ≥ 4. Their second-stage graphs have Δ = 2 (L₁ = 3). The published seven-cycle is a component with D₃ = 0. Its seven edges are `4yes` difference edges, five from (21, 25) and two from (316, 326), and `d3.py controls` checks them. The full per-row table, with |U|, |E|, Δ, the counted vertices' edge origins and the grouped totals, is in [d3_table.md](d3_table.md).

**What this does not show.** These are exact counts for 40 inputs (200 graphs) at M ≤ 10⁴, where m = √M ≤ 100. The ratio D₃/√M = D₃/m is the quantity that S3 of the split must send to 0. These values come from finitely many graphs, and they give no asymptotic density bound and no evidence of a trend in M. The chain's own levels force D₃ = 0 at these sizes, so every positive count comes from a free level or from L₁ = 4. The adversarial maximum of 0.158 at M = 1000 is the largest ratio, and it exceeds every canonical value.

**Controls and checks** (`d3_controls.log`):
- The synthetic controls give K₄ and K₅ + K₄ → 0, the claw K₁,₃ → 1, C₅ and C₇ → 0, W₅ → 6, K₄ plus a pendant → 4, and C̄₇ → 7.
- Every canonical row's |U|, |E| and Δ equal the accepted `census_<M>.log` (80 rows).
- Every reach row reproduces its hit's first sample and the saved induced edges of each odd hole.
- Every adversarial row reproduces the saved n, e and Δ of its trial.

**Reproduce.** From this directory, with CPython 3.12 and its standard library, the following regenerates every `d3_*` file. Two runs took 4 min 45 s and 5 min 47 s wall on 4 cores, with 1.2 GB peak RSS, and gave byte-identical JSONL files.

```sh
sh run_d3.sh
```

Single rows:

```sh
python3 -IB d3.py controls
python3 -IB d3.py canonical 1000 --target singer      # 5 rows, ~1 s
python3 -IB d3.py canonical 10000 --target bose       # 5 rows, ~2 min
python3 -IB d3.py reach reach_500.jsonl --hit 0       # the seven-cycle hit, 5 rows
python3 -IB d3.py adversarial adversarial_1000.jsonl  # the 3 trials at M = 1000 with a degree-3 vertex
```

Each output line is a JSON row with exact integers: M, target and its SHA-256 prefix, sample seed, stage, L, |U|, |E|, Δ, D₃, the counted vertices, D₃/√M to six places, and the edge origins, both at D₃ and over all edges.
