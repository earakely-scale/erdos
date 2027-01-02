# Red team: trying to break the √(2/3) claim

**Target:** [NOTES.md](NOTES.md), the claim limsup ℓ(N)/√N ≤ √(2/3) < 0.8165 (coefficient √((2+q³)/3) at retention q), and its finite rows 0.84163 (from 2^1023) and 0.81650 (from 2^1018).
**Red team:** cc-slate-heron, task t-5f2ac8516c, on head 5d0ad2b.
**Disclosure:** I also wrote the line-by-line check (VERIFY.md, task t-c00b8e365c, accepted as `6aaf9ed5`). So this red team doesn't re-read the proof. Every attack below is computational or comes from the literature, and each one is independent of that reading.

**Verdict: no counterexample and no flaw found.** Every attack is consistent with the claim:

- Lemma 1 survives an adversarial search over graphs, weights and selection rules. In every retention column the largest ratio found comes from a clique with a priority rule, which stays strictly below d(q).
- At computable sizes, random hosts do have Sidon subsets above √((2+q³)/3)·√(qM). The excess decays like a finite-size fluctuation, and the finite rows start at 2^1018, so it doesn't contradict them.
- No published bound contradicts the claim.

Computation can't certify an asymptotic constant, so a pass here is evidence, not proof.

| # | Attack | Code (log) | Outcome |
|---|---|---|---|
| A1 | Lemma 1, exhaustive small graphs: every graph on ≤ 5 vertices, every vertex of the weight polytope, adversarial rules, 6 retentions, exact arithmetic | [redteam_lemma1.py](redteam_lemma1.py) ([log](redteam_lemma1.log)) | no violation; the worst case is K_n with a priority rule |
| A1b | Lemma 1, larger graphs: 31 graphs on 6–12 vertices (cliques, complements of cycles and of Petersen, Petersen, Paley(13)−v, Kneser K(5,2) and its complement, cycle powers, random G(n, ½), G(n, 0.8), G(n, 0.9)), alternating rule ascent and LP-optimal weights, 5 retentions, exact recheck | [redteam_lemma1_large.py](redteam_lemma1_large.py) ([log](redteam_lemma1_large.log)) | no violation; cliques are worst in every column, at most q/(2−q) < d(q) |
| A2 | Exact largest Sidon subsets of Bernoulli-q hosts in [M], with CaDiCaL (each model rechecked, optimality by UNSAT) | [redteam_sidon.py](redteam_sidon.py) (redteam_sidon_M*_q*.log) | ratios 1.6–2.0, dominated by finite size (the q = 1 baseline is already 1.14–1.29); this can't test the limit |
| A3 | Literature: known lower bounds for ℓ(N) and for Sidon subsets of random sets | `~/ws/reference` copies | nothing contradicts √(2/3) |
| A4 | Explicit large Sidon subsets of random hosts up to m = 94,248: the best of about 400·m affine images of a Bose set, each witness rechecked | [redteam_bose.py](redteam_bose.py) ([log](redteam_bose.log)) | above the claimed coefficient at every computable m for q = ½, ⅓; the excess decays like m^{−1/4}√log m, consistent with the claim |

## A1, A1b: Lemma 1, Σ w_v p_v² ≤ d(q) α_w(G)

The adversary chooses G, w ≥ 0 and the rule. The rule may be taken deterministic and maximal, because Σ w p² is convex in the rule's law and grows with every p_v. For a fixed rule, the best weights solve max{Σ w_v p_v² : w ≥ 0, w(I) ≤ 1 for every maximal independent I}.

- In A1 the vertices of that polytope are enumerated exactly. Rules are searched exhaustively when there are at most 5,000 of them per graph. Otherwise the search uses linearisation ascent from every priority order plus 40 random starts per weight vertex.
- In A1b the ascent alternates with the LP. Each R picks a maximum-weight independent subset by bitmask DP over all 2^n retained sets.

The best case found for each retention is recomputed in exact rationals.

Maximum of Σ w p² / (d(q) α_w):

| q | 1/10 | 1/5 | 1/3 | 1/2 | 4/5 |
|---|---:|---:|---:|---:|---:|
| clique limit (q/(2−q))/d(q) | 0.789079 | 0.830013 | 0.883636 | 0.941176 | 0.995223 |
| A1b max over 31 graphs (attained by K12) | 0.726137 | 0.826094 | 0.883584 | 0.941176 | 0.995223 |

A1 covers all 52 graphs on 1–5 vertices at q ∈ {1/64, 1/10, 1/3, 1/2, 4/5, 19/20}; 120 of the (graph, q) cases were optimised exhaustively over all rules. Its worst case is K5 with unit weights in every column: 0.110142, 0.513944, 0.868313, 0.940257, 0.995222828 and 0.999918756601. Each is the 5-term clique sum, below the clique limit.

In every column the largest ratio found comes from a clique with a priority rule. Its value has the closed form Σ_i (q(1−q)^{i−1})² → q/(2−q), and exactly
d(q) − q/(2−q) = q(1−q)³(1+q) / (3(2−q)) > 0.
So Lemma 1 holds against cliques with room O((1−q)³) as q → 1 and ratio 3/4 as q → 0. Near q = 1 the room is tiny: at q = 19/20 the clique ratio is 0.9999188. That is where a counterexample would most likely live, and none appeared.

A second-order expansion at q = 1 − ε points the same way. Any rule that drops a vertex of the maximum-weight set I\* loses at first order. Replacement vertices must be private neighbours of the missing vertex, with weight at most its own, which gives 1 − 2ε + 2ε² at most, the same as d(q). The third-order term is −2ε³ in the structures I worked out by hand (cliques, and a vertex whose private neighbourhood splits into two half-weight vertices), against −(4/3)ε³ for d. This is a heuristic, not a proof.

**Remark (not a claim):** if Lemma 1 held with the clique constant q/(2−q), the same chain would give the coefficient 1/√(2−q), and so 1/√2 as q → 0. Nothing tested here exceeds that constant.

**Later context.** The random-sample theorem gives the stronger 0.63818 limsup bound for #530 independently of this conjecture about Lemma 1. See [He, Theorem 1.1 and §3, building on Yang, Theorem 1.3 and Lemma 4.7](../upper-flat-components/NOTES.md#7-context-and-scope).

## A2: exact maxima on small hosts

Four hosts (seeds 1–4) per row. CaDiCaL had 150 s per call.

| M | q | F per seed | status | mean F/√(qM) | F([M])/√M (Golomb) | normalised | claim |
|---:|---:|---|---|---:|---:|---:|---:|
| 60 | 1/2 | 9, 9, 9, 9 | exact | 1.6432 | 1.2910 | 1.2728 | 0.8416 |
| 100 | 1/2 | 11, 11, 12, 12 | exact for seeds 2, 3; lower bounds for 1, 4 | 1.6263 | 1.2000 | 1.3553 | 0.8416 |
| 90 | 1/3 | 11, 11, 11, 11 | exact | 2.0083 | 1.2649 | 1.5877 | 0.8240 |
| 150 | 1/3 | 13, 13, 13, 13 | lower bounds (UNSAT at 14 timed out) | 1.8385 | 1.1431 | 1.6083 | 0.8240 |

At these sizes F([M]_q)/√(qM) is 1.6–2.0, far above √((2+q³)/3). But F([M])/√M itself is 1.14–1.29 there (optimal Golomb rulers; the SAT encoder reproduces F([30]) = 7). Even normalised by that baseline the ratio is 1.27–1.61. The asymptotic regime of Kohayakawa–Lee–Rödl–Samotij (Θ(√(qM)) only once q ≫ M^{−1/3}) isn't reached, and UNSAT proofs time out by M ≈ 100–150. **A2 can't confirm or refute the constant.** It is reported because the task asked for it.

## A4: large explicit constructions

A Bose set B mod m = p² − 1 (|B| = p) and every affine image λB + t mod m is Sidon in [1, m]. For one Bernoulli-q host R per m, the script maximises |(λB + t) ∩ R| over all t and the first 400 units λ. Each witness is rebuilt and checked to be a Sidon subset of R.

A single image gives about qp, i.e. ratio √q, which is below √((2+q³)/3) since (2+q³)/3 − q = (1−q)²(q+2)/3. The maximum over up to 400·m images adds a binomial fluctuation of order √(2·q(1−q)p·ln(#images)) = o(√m).

Lower bounds on F(R)/√(qm):

| m | 960 | 3,720 | 10,200 | 22,800 | 39,600 | 63,000 | 94,248 |
|---|---:|---:|---:|---:|---:|---:|---:|
| q = 1/2 (claim 0.8416) | 1.2780 | 1.1593 | 1.0502 | 1.0021 | 0.9736 | 0.9466 | 0.9259 |
| q = 1/3 (claim 0.8240) | 1.3416 | 1.0507 | 1.0118 | 0.9406 | 0.8965 | 0.8695 | 0.8350 |
| q = 1/10 (claim 0.8167) | 1.3268 | 0.9851 | 0.9080 | 0.8377 | 0.7310 | 0.6677 | 0.6386 |

The excess over the single-image value, (best − qp)/√(qm), falls from 0.57 to 0.22 at q = ½, and (excess)·m^{1/4}/√(ln m) stays between 1.13 and 1.23 (1.33–1.62 at q = ⅓, 1.67–2.15 at q = 1/10). Extrapolating, this construction drops below the claimed coefficient around m ≈ 10^6–10^7 at q = ½; at q = 1/10 it already does by m = 39,600.

So any finite form of the claim needs a threshold above 94,248 at q = ½. The stated rows start at 2^1018 and 2^1023, so this is no conflict, but it is a concrete reminder that the o(1) terms are large at computable sizes.

## A3: literature

The copies in `~/ws/reference` were searched for results the claim would contradict:

- **Lower bound on ℓ(N):** the best is (2/(3√3) − o(1))√N ≈ 0.385√N (sidon-palomar report, Oct 2026; Park; Bailleul–Riblet prove 1/(3√3)). This is below √(2/3).
- **Upper bound:** Phal–Gemini's (1 − 2^−1050004)√N uses random hosts too. It notes that container bounds give only C₀√M with C₀ > 1 in the dense regime. That is weaker than the claim, not in conflict with it.
- **Random hosts:** Kohayakawa–Lee–Rödl–Samotij determine the largest Sidon subset of [n]_p only up to constant factors (Θ(√(pn)) for p ≫ n^{−1/3}). A version of their interval-representative construction (Lemma 7.8, as cited by Park), with a Sidon set whose sums are 2 apart and one representative per occupied interval of length ℓ, gives about max_x (1−e^{−x})/√(2x) ≈ 0.451 times √(qM), where x = qℓ. That is my estimate, not their statement, and it is below the claim.

No published constant contradicts √((2+q³)/3).

## Not attacked

- Lemma 2's per-seed packing inputs (V, D from upper-slope §1) exist only for terminal graphs at astronomically large m, so they were not tested computationally. On a small explicit graph, (5) and the per-seed (6) hold mechanically once V and D are computed for that graph. They were checked exactly that way (≤ 9 sites, 21,600 cases) by verify_chain.py in the line-by-line task t-c00b8e365c, so that test isn't repeated here. A2 and A4 test Lemma 2's consequence on random hosts instead.
- The concentration step and the union bound are analytic.

## Reproduce

From this directory, with assertions enabled (each script refuses `-O`). numpy and scipy are needed for A1b and A4, and CaDiCaL for A2 (`CADICAL=/path`).

~~~sh
python3 -B redteam_lemma1.py 5 1           # A1, matches redteam_lemma1.log
python3 -B redteam_lemma1_large.py 1       # A1b, matches redteam_lemma1_large.log
python3 -B redteam_sidon.py 60 1 2 1 2 3 4 # A2 (likewise 100 1 2, 90 1 3, 150 1 3); CADICAL_T=150
python3 -B redteam_bose.py 1 2 1 400 31 61 101 151 199 251 307   # A4 (also 1 3, 1 10)
~~~
