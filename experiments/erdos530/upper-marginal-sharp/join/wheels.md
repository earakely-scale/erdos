# Odd wheels W_{2k+1} = C_{2k+1} ∨ K₁: the wheel facet for maximum rules, by reduction to the rim

Task t-2c4df03a87. Notation as in [../NOTES.md](../NOTES.md) §0 (π, γ_v, ρ_v = π_v(2−π_v), c_v), [NOTES.md](NOTES.md) (joins) and [../oddcycle/NOTES.md](../oddcycle/NOTES.md) §0 (patterns, splits, (OC_k)). Rim vertices 0..n−1 with n = 2k+1, i ~ i+1 mod n. The hub is h, adjacent to the whole rim.

**Outcome.**
- **[proved] Theorem WR.** Let k ≥ 2. If (OC_k) holds on C_{2k+1} (the split-averaged rank bound of ../oddcycle/NOTES.md §0, needed only at full-support patterns), then every maximum rule on W_{2k+1} satisfies the wheel facet x(rim) + k·x_h ≤ k at every π ∈ [0,1]^{2k+2}. Randomized rules and any tie-breaking are included. With the triangle facets this is (C_max) on W_{2k+1}. The proof is split by split. Its one finite step, Lemma L, is an exhaustive computation that holds for every k ≥ 2.
- **New: (C_max) on the 9-wheel W₉ at every π** [proved from Theorem WR and (OC_4), cited: ../antihole/NOTES.md §7]. W₉ has 10 vertices and is not h-perfect, so ../antihole Corollary 4 did not cover it.
- (C_max) on W₇ follows the same way from (OC_3) [cited: ../cmax/NOTES.md §2]. This is independent of the exact every-rule enumeration of W₇ in t-35e82982e6 (in review).
- For k ≥ 5, W_{2k+1} needs (OC_k) and nothing more. ../oddcycle/NOTES.md §§4–5 reduce (OC_k) to case (Ω), which is open. So any split-averaging proof of the odd-hole rank facet also proves the odd wheels.
- k = 2 is not covered: (OC_2) is false (17/8 on C₅), and the wheel's own split averages fail on W₅ too (a Bernstein coefficient −1/8, §5). W₅ is [cited: ../antihole/NOTES.md Theorem W], for every rule and with bisection.
- Not covered: (C), the every-rule version, on W₉. Under a maximum-weight rule the hub beats any rim set lighter than t, so Lemma H below fails at full support. So Corollary K1 of [NOTES.md](NOTES.md) §3, which needs (C) on the cone, does not give C₉ ∨ K̄_m.
- The #530 constant is unchanged. The "Proved bounds" table of ../../ROADMAP.md is unchanged.

Labels: **[proved]** a paper proof is in this file; **[cited: file §]**; **[computation]** exact integer/Fraction arithmetic in [wheel_check.py](wheel_check.py) (standard library, argparse, refuses `python -O`), logs in `logs/`.

## 1. Facets of STAB(W_{2k+1}) [cited + computation]

By Theorem J(c) of [NOTES.md](NOTES.md) §1, the facets of STAB(G₁ ∨ G₂) are x ≥ 0 and the normalized sums of a nontrivial facet of each side.
- STAB(C_{2k+1}) has the nontrivial facets x_i + x_{i+1} ≤ 1 and x(C) ≤ k. Odd cycles are t-perfect (classical), and this is [cited: ../cmax/NOTES.md Lemma 2a] for k = 2, 3.
- STAB(K₁) has the single nontrivial facet x_h ≤ 1.

So the facets of STAB(W_{2k+1}) are:
- x ≥ 0;
- the 2k+1 triangles x_i + x_{i+1} + x_h ≤ 1;
- the wheel facet x(rim) + k·x_h ≤ k.

The rim rank x(rim) ≤ k is implied by the wheel facet and x_h ≥ 0.

[computation] `join_check.py facets W7` (logs/facets_W7.log, existing) and `facets W9 --limit 200000` (logs/facets_W9.log, new; `W9` was added to the script's named joins) recheck this exactly. Each list is valid and facet-defining, and its vertex enumeration returns exactly the stable sets.

The triangle facets hold for every rule at every π [cited: ../NOTES.md §5, through ../cmax/NOTES.md Lemma 1a]. Only the wheel facet needs work.

## 2. The rule [proved]

Weights are a ∈ (0,∞)^rim and t > 0 on the hub. They are **generic** if every subset Y of the rim has a *unique heaviest* maximum-cardinality stable set (a unique maximum-cardinality stable set of C[Y] of largest a-weight), and t ≠ a_v for every v. This is exactly what `wheel_rule` in wheel_check.py tests.
- Two lighter maximum-cardinality sets may tie. Example: the 289th draw of the W₁₁ run of §6 (`rules --n 11 --rules 500 --seed 3`, found by cx-north-wren) has weights (6, 16, 9, 19) on rim vertices (5, 6, 8, 9). C[{5,6,8,9}] is the two edges 56 and 89, whose pairs {5,9} and {6,8} both weigh 25, but the heaviest pair {6,9} (35) is unique. So that draw is generic.
- The generic maximum rule F takes the maximum-cardinality stable set of largest weight inside X.
- Write f(Y) for its rim part: the maximum-cardinality stable set of C[Y] of largest a-weight.
- f is the generic maximum-*weight* rule of ../oddcycle/NOTES.md §0 for the weights a + L·1 with L > Σa: a set of larger cardinality is always heavier. Genericity there means that every Y has a unique maximum-weight independent subset. For a + L·1 the maximum-weight independent subsets of Y are exactly its heaviest maximum-cardinality ones, so a + L·1 is generic there iff a is generic here (the condition on t aside), and f_{a+L·1} = f. So (OC_k), stated there for all generic weights, applies to f.

By Lemma 0 of NOTES.md, the stable sets of W[Y ∪ h] are those of C[Y] and {h}. So
- F(Y) = f(Y), and
- F(Y ∪ h) = {h} if Y ∈ 𝓗, and f(Y) otherwise. Here 𝓗 = {Y : α(C[Y]) ≤ 1 and t > M(Y)}, with M(Y) the largest weight of a vertex of Y (M(∅) = 0).

Since n ≥ 5, α(C[Y]) ≤ 1 means that Y is a clique of C: ∅, a vertex or a rim edge. 𝓗 contains ∅ and is closed under subsets.

## 3. Split averages on the wheel

Follow ../oddcycle/NOTES.md §0, on the vertex set of W. A pattern is e ∈ {0,1,2}^{V(W)}, with D = e⁻¹(2), O = e⁻¹(1) and R = D ∪ O. A split is S ⊆ O, with A = D ∪ S and B = D ∪ (O∖S). Write Γ_F(Y) = {v : v ∈ F(Y ∪ v)} (h(Y) in oddcycle) and K(S) = Γ_F(A) ∩ Γ_F(B) ∩ R. Put

  μ_W(e) = 2^{−|O|} Σ_S ( |K(S) ∩ rim| + k·[h ∈ K(S)] ).

**Bernstein form [cited: ../cmax/NOTES.md §2, Remark].** P_W(π) = k − Σ_rim ρ_vγ_v² − k·ρ_hγ_h² has degree ≤ 2 in each π_v. Its degree-(2,…,2) Bernstein coefficient at e is k − μ_W(e). The Remark is stated for the rank facet, and its proof is linear in the facet's coefficients: each term ρ_vγ_v² contributes P(v ∈ K(S)) at e. `wheel_check.py rules` verifies the identity exactly (§5). So **if μ_W(e) ≤ k at every pattern, then P_W ≥ 0 on [0,1]^{2k+2}.**

Call S a **hub split** if h ∈ K(S), that is, h ∈ R, A ∩ rim ∈ 𝓗 and B ∩ rim ∈ 𝓗 (§2).

**Lemma Dom [proved].** At every split, K(S) ∩ rim ⊆ K_C(S). Here K_C is the two-copy set of the rim rule f for the rim pattern e|rim. So if e has no hub split, then μ_W(e) ≤ μ_C(e|rim), the split average of ../oddcycle/NOTES.md §0.
*Proof.* F(Z) is {h} or f(Z ∩ rim). So for a rim vertex v, v ∈ F(Z ∪ v) implies v ∈ f((Z ∩ rim) ∪ v). Without hub splits the hub term is 0. The splits of a hub coin (e_h = 1) do not change K_C. ∎

**Lemma H [proved].** If S is a hub split, then A ∩ rim and B ∩ rim are cliques of C with all weights < t. So Q = R ∩ rim lies in two rim cliques, |Q| ≤ 4, and a_v < t on Q. In particular Q ≠ rim (n ≥ 5), so e|rim has a zero.
*Proof.* This is the definition of 𝓗 (§2). ∎

**Lemma L [computation, exhaustive; every k ≥ 2].** If e has a hub split, then μ_W(e) ≤ k.
*Reduction to a finite check.* By Lemma H, C[Q] is a path forest on ≤ 4 vertices, a_Q < t, and 𝓗 restricted to subsets of Q is the family of all cliques of C[Q].
- For v ∈ R, whether v ∈ K(S) depends only on F on subsets of R, since A ∖ v ∪ v ⊆ R.
- On those subsets, F is given by the path forest, the restriction of f (a maximum rule on C[Q]) and 𝓗.
- So μ_W(e) = (T + k·N_h)/N, where N is the number of splits, N_h the number of hub splits and T = Σ_S |K(S) ∩ rim|. None of T, N_h, N depends on k.
- So μ_W(e) ≤ k ⟺ T ≤ k(N − N_h), which only gets easier as k grows.

`wheel_check.py local` (logs/wheel_local.log) enumerates:
- all 12 path forests on ≤ 4 vertices;
- every maximum rule on each, with any tie-breaking (a superset of the restrictions of generic f);
- every hub family of cliques that contains ∅ and is closed under subsets (a superset of the one family needed);
- every labelling of the forest's vertices by 1 or 2, and every e_h ∈ {0,1,2}.

That is 502 551 cases, of which 964 have a hub split. Over those 964, the largest T/(N − N_h) is **exactly 2**, and N_h = N forces T = 0. Hence μ_W(e) ≤ k for every k ≥ 2. ∎

Equality at k = 2: Q = {u, w} non-adjacent, both labelled 1, and e_h = 1. The 8 splits are:
- 4 hub splits: u and w in different copies. Each has |K ∩ rim| = 1: the vertex in the hub-free copy wins at its own pair.
- 2 splits with u, w and the hub in the same copy: |K ∩ rim| = 2.
- 2 splits with u, w in one copy and the hub in the other: |K ∩ rim| = 0.

So T = 8, N_h = 4 and μ_W = (8 + 4k)/8 = 1 + k/2. This was also checked by hand.

## 4. The theorem [proved]

**Theorem WR.** Let k ≥ 2, and assume (OC_k): μ_C(e) ≤ k for every generic weight vector on C_{2k+1} (in the sense of ../oddcycle/NOTES.md §0) and every full-support pattern e. Then for every generic (a, t), every Bernstein coefficient of P_W is ≥ 0. So the wheel facet holds for the generic maximum rule at every π ∈ [0,1]^{2k+2}.
*Proof.* Take a pattern e.
- If e has a hub split, use Lemma L.
- Otherwise μ_W(e) ≤ μ_C(e|rim) by Lemma Dom. If e|rim has a zero, μ_C ≤ k [cited: ../oddcycle/NOTES.md §1, Corollary Z, every k ≥ 1]. Otherwise use (OC_k) for f = f_{a+L} (§2).
- Apply the Bernstein form of §3. ∎

**Corollary WR′ (all maximum rules) [proved].** Under the same hypothesis, every maximum rule on W_{2k+1} (randomized, any tie-breaking) has Σ_rim ρ_vγ_v² + k·ρ_hγ_h² ≤ k at every π ∈ [0,1]^{2k+2}. With §1 and the triangle facets, (C_max) holds on W_{2k+1}: (ρ_vγ_v²)_v ∈ STAB(W_{2k+1}).
*Proof.* Use the proof of ../cmax/NOTES.md Lemma 1d, with these changes:
- T = {p ≥ 0 : Σ_v w_v p_v²/c_v ≤ k} with w = (1,…,1,k), so h_T(b) = √(k Σ_v b_v² c_v / w_v);
- P* is the convex hull of the marginal vectors of the deterministic maximum rules.

For b ≥ 0, h_{P*}(b) = max over maximum rules of E b(F(X)). For generic b this is attained by the generic maximum rule with weights (b|rim, b_h), and Cauchy–Schwarz gives b·p ≤ h_T(b) as in Lemma 1d. Both sides are continuous in b, which gives π ∈ (0,1]^{2k+2}. A randomized rule is a fixed mixture of finitely many deterministic ones, so its left-hand side is a polynomial in π, and continuity gives the closed box. ∎

**Corollary W₇, W₉.**
- (OC_3) holds: all 148 C₇ classes need no bisection [cited: ../cmax/NOTES.md §2; ../oddcycle/NOTES.md §0].
- (OC_4) holds: all 1 903 classes of the 34 242 generic maximum-weight rules on C₉ need no bisection [cited: ../antihole/NOTES.md §7, logs/bfast_C9.log].

So (C_max) holds on W₇ and on **W₉** at every π.

Where k ≥ 2 and n ≥ 5 are used:
- §2 and Lemma H use them: the cliques of C are then ∅, vertices and rim edges, and Q ≠ rim.
- Lemma L needs k ≥ 2.
- (OC_k) at full support is the only input that is not proved for all k. It fails for k = 2.

## 5. Exact checks [computation]

`wheel_check.py rules` draws random integer (a, t), with t below every rim weight, above every rim weight, or in between. It keeps a draw only if it is generic in the sense of §2 (`wheel_rule` returns None otherwise), so all rules counted below are generic in that sense. For each rule it uses four rational π with denominator 100:
- homogeneous q;
- heterogeneous;
- π_h = 1 with a random rim;
- the hub-only corner (0,…,0,1).

Every 10th rule also gets π ≡ 99/100.

For each (rule, π) it computes γ exactly by enumerating all X ⊆ V(W) and asserts:
- the wheel facet ≤ k;
- the triangle facets ≤ 1;
- the corner value exactly k (there γ_h = ρ_h = 1 and ρ_rim = 0).

On 20 sampled patterns per rule (full rim support, small rim support inside two rim cliques, and uniform), it asserts split by split:
- Lemma Dom: K(S) ∩ rim ⊆ K_C(S);
- Lemma H at every hub split;
- μ_W ≤ k at patterns with a hub split (Lemma L), and μ_W ≤ μ_C at the others;
- μ_C ≤ k at every pattern whose rim part has a zero, with or without a hub split (Corollary Z). That is 27 320, 28 706, 7 400 and 7 416 patterns on W₅–W₁₁: the sampled patterns minus those with full rim support in the table.

It counts full-support patterns with μ_C > k or μ_W > k; these are expected only on C₅/W₅. On every 100th rule for n ≤ 7, and two rules for n = 9, it also verifies the Bernstein identity of §3 exactly over all 3^{n+1} patterns.

| wheel | rules × π | largest wheel LHS − k away from the corner | largest triangle | sampled patterns (with a hub split / full rim support) | full-support μ_C > k / μ_W > k | Bernstein identity | log |
|---|---|---|---|---|---|---|---|
| W₅ | 2000 × 4+ | −3.9e-4 | 0.99988 | 40 000 (3 512 / 12 680) | 527 / 350 (expected: (OC_2) is false) | 20 rules, least coefficient **−1/8** | logs/wheel_rules_5_7.log |
| W₇ | 2000 × 4+ | −1.4e-2 | 0.99943 | 40 000 (2 069 / 11 294) | 0 / 0 | 20 rules, least coefficient 0 | logs/wheel_rules_5_7.log |
| W₉ | 500 × 4+ | −4.1e-2 | 0.99907 | 10 000 (444 / 2 600) | 0 / 0 | 2 rules (3¹⁰ patterns each), least coefficient 0 | logs/wheel_rules_9.log |
| W₁₁ | 500 × 4+ | −8.1e-2 | 0.99814 | 10 000 (349 / 2 584) | 0 / 0 | not run | logs/wheel_rules_11.log |

Every positive run exits with rc = 0 (ALL PASS, or Lemma L: PASS). All asserted lemmas held at every sampled split. On W₅ each full-support pattern with μ_W > k also has μ_C ≥ μ_W > k (Lemma Dom, asserted), so it is an (OC_2) failure, which Theorem WR excludes. Lemma L: logs/wheel_local.log (49 s).

Negative control (logs/wheel_rules_neg.log): with right-hand side k − 1/10, all 120 rules (50, 50, 10 and 10 on W₅–W₁₁) violate the facet at the hub-only corner, for W₇ as 3 > 29/10. 29 more violations occur at other π (20 on W₅, 8 on W₇, 1 on W₉), where the value is within 1/10 of k. The run exits 1, as expected.

## 6. Rerun

```
cd experiments/erdos530/upper-marginal-sharp/join
python3 -B wheel_check.py local                                                  # Lemma L, ~1 min
python3 -B join_check.py facets W7; python3 -B join_check.py facets W9 --limit 200000
python3 -B wheel_check.py rules --n 5 7 --rules 2000 2000 --seed 1 --bern-every 100
python3 -B wheel_check.py rules --n 9 --rules 500 --seed 2 --bern-every 250
python3 -B wheel_check.py rules --n 11 --rules 500 --seed 3 --bern-every 0
python3 -B wheel_check.py rules --n 5 7 9 11 --rules 50 50 10 10 --patterns 2 --bern-every 0 --seed 4 --negative-control   # expected rc=1
```
Python 3.12.3, standard library only. Wall times at host load ~7 on 4 cores, with the five wheel_check runs in parallel: local 49 s, W₅ + W₇ 52 s, W₉ 59 s, W₁₁ 71 s, negative control 3 s; facets W9 249 s (alone, earlier run at load ~10–15).
