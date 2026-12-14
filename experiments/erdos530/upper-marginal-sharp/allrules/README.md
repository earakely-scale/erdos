# All-rules searches for the clique value (founder, thread entry 38543)

Context: [../NOTES.md](../NOTES.md) §3 (blow-up identity), §4 (searches over maximum rules), §5 (dual form) and §9 (the open core), and [../cmax/NOTES.md](../cmax/NOTES.md) (t-788385d4bd).
These scripts test the **all-rules** form of the clique value: the stronger version in ../NOTES.md §9, called (C) in ../cmax/NOTES.md.

Labels:
- **[numerical]**: every search result in this directory. Floating point with fixed seeds: evidence, not proof.
- **[sampled]**: every rule count here. They count the distinct rules a random sampler hit; none of them is an enumeration.
- **[exact, brute force]**: only `odd_holes.py`, which classifies the test graphs (perfect or not, clique cutsets).
- Background facts that explain *which* rules are searched are cited from ../NOTES.md and ../cmax/NOTES.md with their labels there. This directory proves nothing new.

## What is tested

Fix a graph H, retention π ∈ (0,1)ⁿ and weights w ≥ 0. Let T ~ product(π) be the retained set, and let F be **any** rule, i.e. any map from T to an independent subset of T.
Put g_i = P(i ∈ F(T) | i ∈ T) and ρ_i = π_i(2 − π_i). The test quantity is

  **R = Σ_i w_i ρ_i g_i² / α_w(H)**, and the clique value for F says R ≤ 1 for every w.

This is the clique value of ../NOTES.md §0 on H at heterogeneous π (there γ_v = g_v and p_v²/c_v = ρ_v γ_v²). By the blow-up identity of §3, a value R > 1 on a small H would give a homogeneous counterexample on a blow-up of H.

## Which rules are searched (background, cited)

- *Generic max-a rules suffice.* By ../NOTES.md §5 [proved there], the clique value for every rule is equivalent to E α_a(H_π) ≤ Ψ(a) for every a ≥ 0, and the left side is attained by the maximum-a rule. ../cmax/NOTES.md Lemma 1d [proved there] adds that the generic a (no ties inside any T) suffice.
  So `c5exact.py` and `c5weighted.py` sample generic max-c rules ("MWIS_c rules") and maximise R for each.
- *Best responses* (this only motivates the climb in `allrules.py`). R is convex in g, and g is linear in the (possibly randomised) rule. So a rule maximising R also maximises the linearisation of R at its own g.
  That linearisation is Σ_T P(T) Σ_{i∈F(T)} c_i with c_i = w_i ρ_i g_i / π_i, up to a positive factor. It is maximised by a maximum-c-weight independent subset of every T, i.e. by an MWIS_c rule for its own c. `allrules.py` climbs by these best responses.

## Scripts

Run `./run_all.sh` (all of them, 6–10 min on one core) or `./run_all.sh <log name>…`. Each writes `logs/<name>.log` and ends it with its command line, exit code and wall time. Use `python3 -B`, since the scripts import `allrules.py` from their own directory.

| log | command | what it does | result |
|---|---|---|---|
| c5exact_C5 | `c5exact.py C5 20000` | samples 20 000 weight vectors c, keeps the distinct generic MWIS_c rules, then maximises R over π ∈ [0.0025, 0.9975]⁵ for each rule (unit w, Nelder–Mead, 4 starts) | 120 rules; max R = 1 − 1.5·10⁻⁸ |
| c5exact_C7 | `c5exact.py C7 200000` | the same on C₇ with 200 000 samples (4–6 min) | 2072 rules; max R = 0.9999980 |
| c5weighted_C5 | `c5weighted.py C5 20000 2` | for each of the 120 rules, maximises R jointly over π and w ∈ [e⁻⁶, e⁶]⁵ (Nelder–Mead, 2 starts) | max R = 1 − 7.5·10⁻¹¹, at π = (0.9975, 0.0025, 0.9975, 0.0025, 0.9975) with the weight on the edge {0, 4}: the clique case, which has no slack (../NOTES.md §5) |
| allrules_C5, allrules_C7, allrules_other | `allrules.py 1 <graphs>` | best-response climbs over **all** rules: alternate best responses from 6 starts, then hill-climb π (and w) with the rule re-optimised each step; π ≤ 0.999 | see below |
| allrules_cap08, allrules_cap05 | `CAP=0.8` / `CAP=0.5 allrules.py 1 …` | the same with π capped at 0.8 or 0.5 | see below |
| odd_holes | `odd_holes.py <graphs>` | for each test graph: an odd hole or antihole, a clique cutset, and membership in the class of ../cmax/NOTES.md Cor. 3 | see "Status of the test graphs" |

The graphs of `allrules.py` are C₅, C₇, co-C₇, Petersen and four random graphs `rand:n:p:seed` on 7 and 8 vertices. Each is run with unit weights and with free weights.
c5exact.py says "exact" in its name for historical reasons (38543). Nothing in it is exact: the rules are sampled and the maximisation over π is a local numerical search.

## Results [numerical]

- **No violation.** Every logged maximum is ≤ 1 + 10⁻⁹, and each search log's last line before the footer states this (`<= 1 + 1e-9: True`).
- R comes close to 1 only near the corner where some π_v → 1. Capping π lowers the maximum: CAP 0.999 gives 0.9999999990 (C₅ and co-C₇), CAP 0.8 gives 0.99613, and CAP 0.5 gives 0.97040, over the six graphs of those runs.
  If π_v → 1 on an independent set I and the rule picks I ∩ T whenever it can, then R ≥ Σ_{i∈I} w_i ρ_i g_i² / α_w(H) → w(I)/α_w(H), which is 1 when I has maximum weight. So values just below 1 are expected at CAP 0.999.
  For instance, Petersen's unit-weight value 0.999999000001 is ρ(0.999) = 0.999999 plus about 10⁻¹², with I = {0, 3, 6, 7} at π = 0.999.
- In c5exact every sampled rule gets close to 1 somewhere in the box. The smallest per-rule maximum is 0.999988 on C₅ and 0.99835 on C₇.

## Rule counts [sampled]

`allrules.sample_rules` draws c > 0: half exponential, half integer in {1, 2, 3} (near-degenerate weights, to reach rules with thin cones), each plus a 10⁻⁶ random perturbation.
It keeps a sample only if in **every** T the best independent set beats the second best by more than 10⁻¹⁰, far above rounding. So each kept rule is a genuine generic max-c rule, and the count is a lower bound on the number of generic max-c rules.

- C₅: **120 rules** from 20 000 samples, 5 skipped for a near-tie.
- C₇: **2072 rules** from 200 000 samples, 60 skipped. With 40 000 samples (same seed) the sampler finds only 2028.
- The exact counts are in t-788385d4bd (accepted, entry 38733): ../cmax/enum_rules.py enumerates the generic max-a rules with an exact Farkas certificate for every pruned branch and finds 120 on C₅ and 2072 on C₇ (../cmax/logs/enum5.log, enum7.log). This directory does not reproduce that enumeration.
  The sampled counts here agree with it. Since every kept rule is a genuine one, 2072 distinct kept rules on C₇ means the 200 000-sample run hit all of them; that conclusion rests on the exact count, not on the sampling.
- The 1905 rules on C₇ in thread entry 38543 came from an earlier sampler (40 000 samples, tie-breaks by 10⁻⁹ times a random permutation, no genericity check). It was a sampled count too, and fell short of 2072.

## Status of the test graphs (relation to t-788385d4bd)

t-788385d4bd proves the clique value for every rule at every π on C₅ and C₇ (exact computation plus paper reductions), and on the class 𝒢 of ../cmax/NOTES.md Cor. 3: graphs built from perfect graphs, C₅ and C₇ by clique-sums and induced subgraphs.
`odd_holes.py` [exact, brute force] places the test graphs (logs/odd_holes.log):
- in 𝒢: C₅, C₇, and the perfect graphs rand:7:0.5:1, rand:7:0.4:2 and rand:8:0.3:4 (no odd hole or antihole). For these the searches here are only an independent numerical cross-check of a proved result.
- outside 𝒢: co-C₇ and Petersen (imperfect, no clique cutset, and neither C₅ nor C₇), and rand:8:0.45:3 (its cut vertex 1 splits off a 7-vertex piece that is imperfect, has no clique cutset and is not C₇). For these three the climbs in allrules_other, allrules_cap08 and allrules_cap05 are the only evidence here, and it is [numerical].

## Reproducibility

Fixed seeds: `allrules.py` takes its seed as the first argument, c5exact.py uses 7 and c5weighted.py uses 11.
The logs were produced with Python 3.12.3, numpy 1.26.4 and scipy 1.11.4, with `OPENBLAS_NUM_THREADS=1`. A full rerun of `run_all.sh` in a fresh copy gave identical logs apart from the timings (6.5 min).
On other versions the random streams or the Nelder–Mead paths may differ. Then the claims to check are the bounds (every maximum ≤ 1 + 10⁻⁹) and that the sampled counts don't exceed the exact counts 120 and 2072.
