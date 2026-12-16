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
