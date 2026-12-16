# The α = 2 rank facet x(V) ≤ 2 (task t-20fcb0df8f)

Status: **partial results; the claim stays open in general.** Nothing here changes the #530 constant.
Update: [cited: S7graphs.md, t-c800c70719] S7 now holds exhaustively, over every edge-first priority rule, for every H of odd
girth ≥ 7 with n ≤ 9. S7graphs.md derives the rank inequality on the complement from it, which covers C̄₉ for maximum-cardinality
rules.
Update: [cited: S7.md, t-920f518374] S7 holds on every odd cycle C_{2k+1}, k ≥ 3, for every priority rule: a paper proof for
k ≥ 6 (S7.md §8, cx-north-wren's argument) and exhaustive computation for k = 3, 4, 5 (S7.md §2). With the reduction of §4
this gives the rank facet on every odd antihole C̄_{2k+1}, k ≥ 3, for generic maximum-a rules.

Outcome, with labels (details in the sections below):
- [proved] **Lemma C** (§2): for any generic maximum-a rule on any graph and any clique C of G, every pattern has split
  average |K ∩ R ∩ C| ≤ 1. **Corollary:** bipartite H (perfect G) satisfies the claim pattern by pattern.
- [proved] **Reduction for odd antiholes** (§4): the claim for G = C̄_{2k+1} follows from one combinatorial statement about
  full-support patterns of the cycle C_{2k+1} (Conjecture S7 restricted to H = C_{2k+1}).
- [proved] **Top-edge lemma** (§4): every excess split separates the top H-edge of R.
- [proved, exact series] top-2 rule: S → 5/2 (§3), and where triangle-freeness enters (§3).
- [computation] The claim holds on all 107 + 778 non-bipartite triangle-free H with n = 8, 9, at 1000 random generic (a, π)
  each (§5). Split averaging fails (17/8) on every H with odd girth 5 and n ≤ 8, but holds on every H with odd girth ≥ 7 and
  n ≤ 9 for 300 random rules each (§4): this is Conjecture S7. On the full-support patterns of C₇, C₉, C₁₁ (3000 weight
  and 3000 abstract rules each) and C₁₃ (200 + 200), every sampled rule has a maximum of exactly 2 (§4).
- [cited: ../antihole/NOTES.md §2] C̄₇ is exact, so S7 holds for H = C₇.
- **Open:** odd girth ≥ 7 in general (the odd antiholes are settled by S7.md, see the update above), and every
  H with odd girth 5 beyond the C₅ blow-ups and n ≤ 8 (these need more than split averaging, e.g. bisection).

## 0. Statement and notation

H is triangle-free and non-bipartite, and G is its complement, so α(G) = 2. Each vertex v is retained independently with
probability π_v ∈ (0,1); X is the retained set. The maximum-cardinality independent sets of G[X] are the H-edges inside X,
or the single vertices if H[X] has no edge. For generic a ≥ 0 (distinct values, distinct H-edge sums) the **maximum-a rule**
f(X) is the H-edge uv ⊆ X with the largest a_u + a_v, or else the max-a vertex of X.

γ_v = P(v ∈ f(X₋ᵥ + v)), ρ_v = π_v(2 − π_v), p_v = π_v γ_v, c_v = π_v/(2 − π_v). The claim is

  **S(a, π) := Σ_v ρ_v γ_v² = Σ_v p_v²/c_v ≤ 2.**

Two copies [cited: ../NOTES.md §1]. X, X′ are independent retentions, R = X ∪ X′, and
K = {v : v ∈ f(X₋ᵥ + v) and v ∈ f(X′₋ᵥ + v)}. Then P(v ∈ K ∩ R) = ρ_v γ_v², so S = E|K ∩ R|.

Patterns and splits [proved; this is the Bernstein form of cmax/NOTES.md §2, Remark]. Write I = X ∩ X′ and D = X Δ X′, so
R = I ∪ D, and S ⊆ D for the part of D in X (the *split*): X = I ∪ S, X′ = I ∪ (D ∖ S).
P(X, X′) = Π_v π_v^{e_v}(1 − π_v)^{2 − e_v} with e_v = [v ∈ X] + [v ∈ X′], so given the pattern (I, D) all 2^{|D|} splits
are equally likely. Hence

  **if every pattern has split average avg_S |K ∩ R| ≤ 2, then S(a, π) ≤ 2 for every π.**

Locality [proved]. For X, X′ ⊆ R the set K ∩ R uses f only on subsets of R, and f(Y) depends only on H[Y] and a.
So the split averages at patterns with I ∪ D = R are those of the induced subgraph H[R] at its full-support patterns.

## 1. Structure of K ∩ R [proved]

Order the *structures* (H-edges by a-sum, then single vertices by a, every edge above every vertex), and let σ(Y) be the
best structure inside Y. Then f(Y) is that structure, and:

- **Pivots.** v ∈ f(Y ∪ v) ⟺ σ(Y ∪ v) > σ(Y ∖ v). (If the best structure of Y ∪ v avoids v it is also the best of Y ∖ v;
  if it contains v it beats everything in Y ∖ v, by genericity.)
- **Consistency.** If f(Y) ⊆ Y′ ⊆ Y then f(Y′) = f(Y).
- K ∩ X ⊆ f(X) and K ∩ X′ ⊆ f(X′), so K ∩ R ⊆ f(X) ∪ f(X′) and |K ∩ R| ≤ 4.
  If both H[X] and H[X′] are edgeless, |K ∩ R| ≤ 2. The value 4 needs H-edges in both copies.
- Pointwise |K ∩ R| ≤ 2 is **false**: on C₅ (as H) with a = (134, 847, 764, 255, 495), X = {0, 4}, X′ = {1, 3, 4} gives
  K ∩ R = {0, 3, 4} [computation, by hand from the definitions].

## 2. Lemma C: cliques of G, split by split [proved]

**Lemma C.** Let f be a generic maximum-a rule on any graph G (any α), and C a clique of G. At every pattern,
avg_S |K ∩ R ∩ C| ≤ 1.

*Proof.* An independent set meets C at most once, so |K ∩ X ∩ C| ≤ 1 and |K ∩ X′ ∩ C| ≤ 1. A vertex of K ∩ I lies in
f(X) ∩ f(X′). So |K ∩ R ∩ C| = 2 means K ∩ R ∩ C = {s, t} with s ∈ S, t ∈ D ∖ S, s ∈ f(X), t ∈ f(X′), t ∈ f(X + t) and
s ∈ f(X′ + s). Map S to S̃ = S − s + t, so X̃ = X − s + t and X̃′ = X′ − t + s.
- F := f(X + t) contains t, hence not s, so F ⊆ X̃ ⊆ X + t, and consistency gives f(X̃) = F ∋ t. Likewise
  f(X̃′) = f(X′ + s) ∋ s.
- s ∉ K̃: s ∈ X̃′ ∖ X̃ would need s ∈ f(X̃ + s) = f(X + t), which already contains t ∈ C.
  t ∉ K̃ for the same reason.
- r ∈ C ∖ {s, t}: if r ∈ X̃, then r ∈ K̃ would need r ∈ f(X̃), which already contains t. If r ∈ X̃′, the same holds with s.
- So K̃ ∩ R ∩ C = ∅. The map is injective: t is the C-vertex of f(X̃) and s the C-vertex of f(X̃′), so S = S̃ − t + s.

Splits with two C-vertices in K therefore inject into splits with none, and the average is ≤ 1. ∎

This extends the |C| = 2 case for any rule, proved in Lemma E of ../oddcycle/NOTES.md as part of the reduction of the odd-cycle bound to the then-open case Ω (t-581992d587, accepted as `cbe1cef3`).

**Corollary [proved].** If H is bipartite with parts P, Q, then P and Q are cliques of G covering V, so every pattern has
split average ≤ 2. This re-proves the perfect (two-clique) case split by split. Triangle-freeness is not used.

[alpha2_check.py `clique`, computation] checks every step on all triangle-free H with 2 ≤ n ≤ 8 (581 graphs, bipartite ones
included), 3 random rules each, every maximal H-independent set C and every pattern: 4 605 362 swaps, each swapped split
has K̃ ∩ C = ∅, the swap map is injective, and bipartite H have split averages ≤ 2 (132 s). Log: logs/clique.log.

## 3. Where triangle-freeness must enter [proved; exact computation]

The top-2 rule (f(X) = the two largest a in X, ignoring H) has |f| ≤ 2 but S → 5/2 [founder, t-082a71beaf post 40099].
With n → ∞ vertices at retention ε, γ_j = (1 − ε)^j + jε(1 − ε)^{j−1}. Summing the series exactly,
S_∞(ε) = 1 + 2cr/ρ + c²r(1 + r)/ρ² with r = (1 − ε)², c = ε/(1 − ε), ρ = ε(2 − ε), and S_∞(ε) → 5/2 as ε → 0
(Poisson form 2∫₀^∞ e^{−2t}(1 + t)² dt = 5/2). `alpha2_check.py top2` prints S_∞ at ε = 1/2 … 10⁻⁶ in Fractions,
all in (2, 5/2), and finite-n values above 2.

**Where the hypothesis is used [proved].** The top-2 rule picks a pair from the uniform rank-2 system on n points (every pair
allowed). That system is not the set of maximum independent sets of any graph G with α(G) = 2. Every pair would have to be
independent in G, so G would be edgeless (H = K_n, full of triangles), and then the maximum independent set of G[X] is X itself,
not a pair. The proofs here use the hypothesis in two places.
- *Every structure is an independent set of G.* f(X) is an H-edge or a single vertex, so it meets every clique of G at most
  once. Lemma C (§2) runs on exactly this. For the top-2 system every pair is allowed, so the only "cliques" met at most once
  are single points, and Lemma C says nothing.
- *Few cliques cover V.* The Corollary (§2) needs V to be covered by two cliques of G, i.e. H bipartite. With H non-bipartite
  and triangle-free, the analogue is Conjecture S7 (§4). Its hypothesis, odd girth ≥ 7, is stronger than triangle-free, because
  odd girth 5 already breaks split averaging (17/8). So S7 uses the absence of short odd cycles in H, a strengthening of
  triangle-freeness, and C₅-type graphs need the finer bisection argument of ../cmax/NOTES.md.

## 4. Split averages on non-bipartite H [computation]

`alpha2_check.py split` computes, for random generic rules, the largest split average of |K ∩ R| over all patterns,
exactly (integer counts).

- **Odd girth 5 (H has an induced C₅):** every one of the 126 such graphs with n ≤ 8 has a rule whose largest split average
  is exactly **17/8 > 2** (20 rules per graph; logs/split_og5.log). So split averaging alone cannot prove the claim when H
  contains C₅. C₅ itself is proved exactly with bisection [cited: ../cmax/NOTES.md].
- **Odd girth ≥ 7:** 1 graph with n = 7 (C₇), 3 with n = 8 and 22 with n = 9. Every split average is ≤ 2: 300 rules per graph
  (logs/split_og7.log). A scratch run with 2000 rules per graph agrees on the 9 graphs it reached before its time cap
  (C₇, the three n = 8 graphs and five n = 9 graphs). The maximum 2 is attained on every one of them.
- **C̄₇ exactly, all rules [cited: ../antihole/NOTES.md §2].** All 8 790 classes of generic maximum-weight rules on C̄₇
  pass bern_fast.py with no bisection. By the Remark of ../cmax/NOTES.md §2 every degree-(2,…,2) Bernstein coefficient is a
  split average of 2 − |K ∩ R|, so for H = C₇ the split-average statement below holds for every rule at every pattern.
- **Abstract priority rules.** Replace the weights by an arbitrary priority list of the H-edges followed by an arbitrary list
  of the vertices (f(X) = the first listed structure inside X; not every such rule comes from weights). On the same 26 graphs,
  300 random lists each, every split average is still ≤ 2 (logs/split_og7_abstract.log). So the statement below may be purely
  combinatorial and need no weights.

**Conjecture S7.** If H is triangle-free with odd girth ≥ 7 (bipartite included), every generic maximum-a rule has split
average ≤ 2 at every pattern. By §0 this would prove the claim for every such H, including every odd antihole C̄_{2k+1},
k ≥ 3, so C̄₉ too. By locality it is enough to handle full-support patterns (I ∪ D = V) of non-bipartite graphs with odd
girth ≥ 7. The bipartite case is the Corollary of §2.

**Reduction for odd antiholes [proved].** Every proper induced subgraph of C_{2k+1} is a linear forest, hence bipartite, so by
locality and the Corollary of §2 the claim for G = C̄_{2k+1} follows from the full-support case of C_{2k+1} alone: for every
rule and every I ⊆ V, the average over S ⊆ V ∖ I of |K| with X = I ∪ S, X′ = V ∖ S is ≤ 2.

[computation, `alpha2_check.py cycle`, logs/cycle*.log] Full-support split averages on C_n. These are random rules, not all
rules, so they give evidence for S7 on cycles and are not a proof for C̄₉.

| n | maximum-a rules | abstract priority rules | largest split average | rules reaching exactly 2 |
|---|---|---|---|---|
| 5 | 3000 (2019 above 2) | 3000 (304 above 2) | 17/8 at I = ∅ | the rest |
| 7, 9, 11 | 3000 each | 3000 each | 2 | every rule |
| 13 | 200 | 200 | 2 | every rule |

Every sampled rule with n ≥ 7 attains 2 exactly, so S7 on cycles has no slack to spend. The logs print one maximizing I per
length: an H-edge in most lines, and {0, 4} for the C₇ weight rule.

Partial steps toward S7 [proved unless marked].
- *Top edge.* Let uw be the first H-edge of R in the priority list (uw = f(R)). If u ∈ I or w ∈ I, every split has
  K ∩ R ⊆ {u, w}, so |K ∩ R| ≤ 2. The copy Y containing both u and w has f(Y + v) = uw for every v ∈ R, so
  pv(Y) ∩ R = {u, w}. (Vertices outside R can still be pivotal, so the bound is for K ∩ R, not K.) If u, w ∈ D, the splits with
  u, w on the same side also have |K ∩ R| ≤ 2, since then K ∩ R = {u, w} ∩ pv(other copy). So all excess comes from splits
  separating the top edge.
- *Deleting the top edge.* With H′ = H − uw and the same lists, a split separating u (in X) and w (in X′) has
  K ∩ R = (K′ ∩ R) ∪ ({w} ∩ pv′(X′)) ∪ ({u} ∩ pv′(X)), where ′ means the rule on H′.
  *Proof.* f and f′ differ only on sets containing uw. For v ∈ R the set X + v contains uw only when v = w, and then
  f(X + w) = uw. So pv(X) ∩ R = ((pv′(X) ∖ {w}) ∪ {w}) ∩ R, and symmetrically pv(X′) ∩ R = ((pv′(X′) ∖ {u}) ∪ {u}) ∩ R.
  Intersecting gives the formula: w ∈ K iff w ∈ pv′(X′), u ∈ K iff u ∈ pv′(X), and K agrees with K′ off {u, w}. ∎
  [computation, scratch] This is not monotone in the pattern sums: about 20% of patterns on C₅, C₇ have a larger sum for H than for H′.
- *Pair swap.* Suppose a split has |K ∩ R| ≥ 3 and contains an H-non-adjacent pair s ∈ S, t ∈ D ∖ S, both in K. (`steps`
  finds such a pair in every excess split it checks [computation].) The Lemma C swap S − s + t gives a split X̃ = X − s + t,
  X̃′ = X′ − t + s with s, t ∉ K̃ and **K̃ ∩ R ⊆ (f(X + t) − t) ∪ (f(X′ + s) − s)**, so |K̃ ∩ R| ≤ 2.
  *Proof.* f(X + t) contains t and not s, since s and t are not H-adjacent. So f(X + t) ⊆ X̃ ⊆ X + t, and consistency gives
  f(X̃) = f(X + t) = f(X̃ + s). Hence s ∉ pv(X̃), and a vertex v ≠ t of X̃ is in pv(X̃) only if v ∈ f(X + t) − t. The same holds
  for X̃′ with s and t exchanged, and R = X̃ ∪ X̃′. ∎
  The containment is for K̃ ∩ R only. In §1's C₅ example, swapping 0 and 3 gives K̃ = {2}, outside R = {0, 1, 3, 4}, while the
  union is {1, 4}. So K̃ ∩ R = ∅.
  [computation] `alpha2_check.py steps` checks the top-edge statements, the deletion identity and this corrected swap split by
  split, for every pattern (I, D) and every swap pair. It covers this C₅ example and all 130 non-bipartite triangle-free H with
  5 ≤ n ≤ 8 under 20 rules each, alternating maximum-a weights and abstract lists: 80 126 500 top-edge splits with u or w in I,
  32 050 600 same-side and 32 050 600 separating splits, 4 089 276 excess splits and 4 410 996 swap pairs, 51 s.
  Log: logs/steps.log.
  [computation, scratch] On C₅ and C₇ (5 random rules each) the image usually has |K̃ ∩ R| ≤ 1, but a few excess splits
  (6 on C₅, 8 on C₇) have only images with |K̃ ∩ R| = 2. Grouping the four splits that differ on the top edge doesn't help
  either: their sum exceeds 8 for some groups on C₇ and C₉. So a proof has to average over more than one local move.

## 5. The claim itself [computation]

`alpha2_check.py claim --n 8` and `--n 9`: for each of the 107 + 778 non-bipartite triangle-free H, 1000 random generic (a, π)
(200 rules × 5 retention vectors, π_v = m_v/1000, drawn uniform, small, near-one or with one or two tiny coordinates), S
computed exactly in integers. No violation. The largest values are 1.99998962 (n = 8) and 1.99999851 (n = 9). The
`--selftest` flag compares the fast rule with a definition-level one (largest-weight maximum independent set of G[X]) on every X,
and S with a definition-level Fraction computation of γ_v, once per graph. Logs: logs/claim_n8.log, logs/claim_n9.log.

## Rerun

Committed logs, each ending in `rc=0`: logs/gen.log, top2.log, claim_n8.log, claim_n9.log, clique.log, split_og7.log,
split_og7_abstract.log, split_og5.log, cycle.log, cycle_abstract.log, cycle13.log, cycle13_abstract.log, steps.log (one per
line below, in order). All runs are seeded, so the logs reproduce exactly except for the timings.
`claim` draws every retention numerator strictly between 0 and d and asserts it, for every d ≥ 2. Its last batch honours
--samples. For d ≥ 10 the draws are unchanged, and claim_n8.log reproduces line for line after this fix.

```
python3 -B alpha2_check.py gen 9 --cache $TMPDIR/tf9.json           # 410/107 and 1897/778, ~50 s
python3 -B alpha2_check.py top2
python3 -B alpha2_check.py claim --n 8 --selftest --cache $TMPDIR/tf9.json    # ~15 s
python3 -B alpha2_check.py claim --n 9 --selftest --cache $TMPDIR/tf9.json    # ~4 min on 3 cores
python3 -B alpha2_check.py clique --n 2 3 4 5 6 7 8 --rules 3 --cache $TMPDIR/tf9.json
python3 -B alpha2_check.py split --n 7 8 9 --ogmin 7 --rules 300 --expect le2 --cache $TMPDIR/tf9.json
python3 -B alpha2_check.py split --n 7 8 9 --ogmin 7 --rules 300 --expect le2 --abstract --cache $TMPDIR/tf9.json
python3 -B alpha2_check.py split --n 5 6 7 8 --ogmin 5 --ogmax 5 --rules 20 --expect gt2 --cache $TMPDIR/tf9.json
python3 -B alpha2_check.py cycle --n 5 7 9 11 --rules 3000                   # ~2.5 min on 4 cores
python3 -B alpha2_check.py cycle --n 5 7 9 11 --rules 3000 --abstract
python3 -B alpha2_check.py cycle --n 13 --rules 200                           # ~1 min on 4 cores
python3 -B alpha2_check.py cycle --n 13 --rules 200 --abstract
python3 -B alpha2_check.py steps --n 5 6 7 8 --rules 20 --cache $TMPDIR/tf9.json          # ~1 min on 4 cores
```
