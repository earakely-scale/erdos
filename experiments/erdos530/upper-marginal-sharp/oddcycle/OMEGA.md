# Case (Ω) on odd cycles: patterns without four consecutive ones

Task t-c87780d955. Builds on [NOTES.md](NOTES.md) in this folder (t-581992d587): §0 for the setting, §1 for Lemma E and the identity μ = k + ½ − ½ Σ_e s_e, and §5 for case (Ω).

**Theorem P3 [proved].** For every k ≥ 2, the bound μ(e) ≤ k holds at every pattern with R = V whose one-copy set O contains no four consecutive vertices (§3). This covers 1 823 of the 3 232 (Ω) patterns of the 148 C₇ classes. Section 4 exhibits the obstruction when O contains four consecutive vertices. A subsequent proof with exact computation settles all such patterns for k ≥ 3. [Four consecutive one-copy vertices](OMEGA4.md)

Labels:
- **[proved]**: the paper proof is in this file.
- **[cited: file §]**: proved or computed in the file named.
- **[computation]**: [omega_check.py](omega_check.py), exact integer arithmetic, on the rules named in §5.

## 0. Setting and two counting facts

The setting is that of NOTES.md §0. C = C_{2k+1}, n = 2k+1, a is generic, f(Y) is the maximum-a independent subset of Y, and h(Y) = {v : v ∈ f(Y + v)}. Only patterns with R = V matter (Corollary Z), so D = e⁻¹(2) and O = V ∖ D. A split S ⊆ O gives A = D ∪ S, B = D ∪ (O ∖ S) and K(S) = h(A) ∩ h(B). An *O-edge* is an edge with both ends in O. Its *coins* are *opposite* at S if one end is in S and the other is not.

Two facts are used throughout.
- (F0) For v ∈ Y, v ∈ h(Y) ⟺ v ∈ f(Y). So K ∩ A ⊆ f(A) and K ∩ B ⊆ f(B) [cited: NOTES.md §1, proof of Lemma E].
- (F1) If z ∈ Z ∖ f(Z), then f(Z − z) = f(Z). The reason: f(Z) ⊆ Z − z, and it is the unique maximum over a smaller family that still contains it.

**Edge counts [proved].** For a split S, let j(S) be the number of edges with both ends in K(S), and j̄(S) the number with both ends outside K(S). Every edge inside K(S) is an O-edge with opposite coins [cited: NOTES.md §1, proof of Lemma E].

Counting edge–vertex incidences on the cycle gives 2|K| = 2j + c and 2(n − |K|) = 2j̄ + c, where c is the number of edges with one end in K. Also j + j̄ + c = n. So

  2|K(S)| = n + j(S) − j̄(S),  and hence  μ(e) ≤ k ⟺ Σ_S (j̄(S) − j(S) − 1) ≥ 0.

Since n is odd, j̄ ≡ j + 1 (mod 2), so **g(S) := j̄(S) − j(S) − 1 is even**, and μ(e) ≤ k ⟺ Σ_S g(S) ≥ 0. In particular **j̄(S) ≥ 1 whenever j(S) = 0**: an independent K misses an edge of the odd cycle. This is Lemma I of NOTES.md §2. (Σ_e s_e = E[j̄ − j], so this is the identity of NOTES.md §1 again.)

## 1. The flip lemma [proved]

**Lemma W.** Let uv be an edge and S a split with u ∈ A ∖ B, v ∈ B ∖ A and u, v ∈ K(S). Let t be the other neighbour of u and w the other neighbour of v. Let S′ be S with the coins of u and v flipped, so A′ = A − u + v and B′ = B − v + u. Then:
- (a) f(A′) = f(A + v) ∋ v and f(B′) = f(B + u) ∋ u;
- (b) u, v ∉ K(S′);
- (c) if w ∈ A then w ∉ K(S′), and if t ∈ B then t ∉ K(S′);
- (d) if w ∈ B then w ∉ K(S), and if t ∈ A then t ∉ K(S).

*Proof.*
- (a) v ∈ h(A) means v ∈ f(A + v). Since u ∈ A + v is adjacent to v, u ∉ f(A + v), and (F1) gives f(A + v − u) = f(A + v). The B side is symmetric, using u ∈ h(B).
- (b) u ∈ h(A′) would mean u ∈ f(A′ + u) = f(A + v), but v ∈ f(A + v) and uv is an edge. Likewise v ∈ h(B′) would mean v ∈ f(B + u) ∋ u.
- (c) n ≥ 5, so w ∉ {u, v}. If w ∈ A then w ∈ A′, and by (F0) w ∈ h(A′) ⟺ w ∈ f(A′) = f(A + v). That set contains v, a neighbour of w. The t side is symmetric.
- (d) v ∈ K ∩ B ⊆ f(B) by (F0). If w ∈ B, then w ∈ h(B) ⟺ w ∈ f(B), which contains v. ∎

The proof of Lemma E (NOTES.md §1) is (b). (c) adds the outer neighbours whose coin agrees with the end beside them after the flip, or which lie in D. Every vertex of D lies in A ∩ B, so (c) applies to it.

## 2. One O-edge [proved, every k ≥ 2]

**Theorem P1.** If R = V and O induces exactly one edge uv, then μ(e) ≤ k. More precisely, every split with |K(S)| > k has |K(S)| = k + 1 and uv ⊆ K(S), and the flip S′ of Lemma W has |K(S′)| ≤ k − 1.

*Proof.*
- The only edge K(S) can contain is uv. If uv ⊄ K(S), K(S) is independent and |K(S)| ≤ k.
- If uv ⊆ K(S), then K(S) − u is independent, so |K(S)| ≤ k + 1. Name the ends so that u ∈ A ∖ B.
- t and w are adjacent to u and v. They are not in O, since uv is the only O-edge, so they are in D ⊆ A ∩ B.
- By Lemma W (b, c), K(S′) avoids t, u, v, w and contains no edge. So K(S′) is an independent set of the path C − {t, u, v, w}, which has 2k − 3 vertices, and |K(S′)| ≤ k − 1.
- The flip is an involution. It maps the splits with |K| = k + 1 injectively to splits with |K| ≤ k − 1, so Σ_S (|K(S)| − k) ≤ 0. ∎

## 3. O a matching, and no four consecutive ones [proved, every k ≥ 2]

**Theorem P2.** Suppose R = V and O contains no three consecutive vertices, so the O-edges form a matching. Then μ(e) ≤ k.

*Proof.* Call each O-edge e = uv a *pair*, with outer neighbours t (of u) and w (of v). Both t and w lie in D: if one were in O, O would have three consecutive vertices.

For a split S, let X(S) be the number of pairs whose coins are opposite at S and whose window {t, u, v, w} is disjoint from K(S).

1. **j(S) is the number of pairs inside K(S).** An edge inside K is an O-edge (§0), and the O-edges are the pairs.
2. **j̄(S) ≥ 3X(S).** If the window of a pair is disjoint from K, the three edges tu, uv and vw have both ends outside K. These are exactly the edges with an end in {u, v}. Distinct pairs are disjoint and non-adjacent, so no edge has an end in both, and their three-edge sets are disjoint.
3. **Σ_S j(S) ≤ Σ_S X(S).** Fix a pair e. Let S be a split with e ⊆ K(S). The coins of e are opposite at S [cited: NOTES.md §1]. Since t, w ∈ D ⊆ A ∩ B, Lemma W (b, c) says the flip S′ has opposite coins on e and a window disjoint from K(S′). The flip is an involution, so it is injective. So #{S : e ⊆ K(S)} ≤ #{S : e counted in X(S)}. Sum over the pairs and use 1.

Now bound each split's term g(S) = j̄(S) − j(S) − 1.
- If X(S) = j(S) = 0, then g(S) ≥ 0 by the parity fact of §0.
- Otherwise g(S) ≥ 3X(S) − j(S) − 1, by 2.

Let M be the number of splits with X(S) ≥ 1 or j(S) ≥ 1. Then M ≤ Σ_S X(S) + Σ_S j(S). So

  Σ_S g(S) ≥ 3 Σ X − Σ j − M ≥ 2 Σ X − 2 Σ j ≥ 0,

by 3. By §0 this is μ(e) ≤ k. ∎

**Theorem P3.** Suppose R = V and O contains no four consecutive vertices. Then μ(e) ≤ k.

P3 contains P1 and P2. Its proof needs only two out-of-K edges per flipped edge, because it uses that g is even.

*Proof.* If O has no edge, this is Lemma I (NOTES.md §2). Otherwise O ≠ V, since n ≥ 5.

Every O-edge e has an end p_e whose other neighbour d_e is in D. If neither end had one, both outer neighbours would be in O (R = V), and O would contain four consecutive vertices. When both ends qualify, fix one. Let ε_e be the edge p_e d_e.

A *unit* is a pair (S, e) with e ⊆ K(S). By §0 there are Σ_S j(S) units. The *image* of a unit is the split S′ obtained from S by flipping the coins of e. Let x(S′) be the number of units with image S′.
1. **At the image, e and ε_e have both ends outside K(S′).** The ends of e are out by Lemma W (b). Since d_e ∈ D ⊆ A ∩ B, Lemma W (c) puts d_e out whichever end of e lies in A ∖ B.
2. **j̄(S′) ≥ 2x(S′).** S′ and e determine S, so the units with image S′ have distinct edges e. The 2x(S′) edges e and ε_e are pairwise distinct:
   - each e is an O-edge, and no ε_e is (d_e ∈ D);
   - ε_e determines e, because its O end p_e lies in only one O-edge (its other neighbour is d_e).
3. **g(S) ≥ 2x(S) − 2j(S).** By 2, g(S) ≥ 2x(S) − j(S) − 1, and g(S) is even (§0).
   - If j(S) is even, the right side is odd, so g(S) ≥ 2x(S) − j(S).
   - If j(S) is odd, g(S) ≥ 2x(S) − j(S) − 1.
   - Either way g(S) ≥ 2x(S) − 2j(S).
4. Σ_S x(S) is the number of units, which is Σ_S j(S). So Σ_S g(S) ≥ 0, which is μ(e) ≤ k by §0. ∎

**Where k is used.** Nowhere. P1–P3 hold for every k ≥ 2, with no hypothesis on the weights beyond genericity. (n ≥ 5 is used in Lemma W (c), so that t, u, v and w are distinct.)

This agrees with C₅. Each of the two failing C₅ classes fails at exactly two patterns: the all-ones pattern, and one pattern with |D| = 1 whose O is a run of four vertices [cited: NOTES.md §0]. Both have four consecutive ones. The dependence on cycle length therefore occurs among patterns with four consecutive one-copy vertices. On C₅ the bound fails for patterns whose longest O-run has length 4 or 5; on C₇, C₉, C₁₁ and C₁₃ no sampled pattern fails (§5).

**What this covers in (Ω) [computation, §5].**
- 148 C₇ classes: 1 823 of the 3 232 (Ω) patterns, of which 927 have O a matching and 712 have one O-edge.
- 1 000 random C₉ rules: 12 504 of the 28 043 (Ω) patterns (5 590 + 6 914 with longest O-run 2 and 3).

The share falls as n grows, because long O-runs become typical.

## 4. The obstruction to the P3 argument

Consider an (Ω) pattern where O contains four consecutive vertices. The proof of P3 needs, for each unit, a second out-of-K edge at its image, attributed to it alone.

Lemma W (c) frees an outer neighbour w of v only when w ∈ A. That means w ∈ D, or w ∈ O with its coin opposite to v's at S. It fails exactly for an O-edge uv whose outer neighbours t, w are in O with coins (A, A, B, B) on t, u, v, w. Then the flip makes the coins alternate (A, B, A, B), and Lemma W guarantees only u, v ∉ K(S′), one edge instead of two.

**Eligible outer edges are never shared [proved].** cx-north-wren pointed this out in review (thread of t-c87780d955). An earlier version of this paragraph said the opposite, and that was wrong. Take a unit (S, uv) with u ∈ A ∖ B. Call its outer edge vw *eligible* if w ∈ A, and its outer edge tu eligible if t ∈ B. These are the edges whose outer end Lemma W (c) frees.

Take vw eligible, with image S′. Both ends are outside K(S′), by Lemma W (b) and (c).
- v ∈ A′ ∖ B′ and w ∈ A′. So vw is not an O-edge with opposite coins, and it is no unit's imaged edge.
- No imaged edge at S′ has w as an end. If w ∈ D, w lies on no O-edge. If w ∈ O, w ∈ A′ ∖ B′, so it would be that edge's A′ end. Lemma W (a), applied to both units, would then put the adjacent vertices v and w into the independent set f(A′).
- The only imaged edge at S′ with v as an end is uv.

So distinct units at the same image claim distinct eligible edges. These are also distinct from the imaged edges. At every image S′, j̄(S′) ≥ x(S′) + x₁(S′), where x₁(S′) counts the units at S′ that have an eligible outer edge. cx-north-wren's direct enumeration found no shared outer edge in any of the 39 198 C₇ units.

The obstruction is a unit with no eligible outer edge, which is the (A, A, B, B) unit above. An example on C₅ uses a = (40, 30, 20, 30, 20), D = {4} and S = {2, 3}:
- K(S) = {1, 2, 4}, and the unit (S, 12) has coins (B, B, A, A) on 0, 1, 2, 3.
- Its image S′ = {1, 3} has K(S′) = {0, 3}. The imaged edge 12 is the only edge with both ends outside K(S′).

The same happens on a longer cycle whose longest O-run is 4. The example on C₁₁ uses a = (44, 34, 58, 35, 55, 50, 46, 51, 36, 59, 53) and D = {0, 3, 8}, so the longest O-run is 4, 5, 6, 7:
- At S = {4, 5, 9, 10}, K(S) = {0, 2, 5, 6, 9}, and the unit (S, 56) has coins (A, A, B, B) on 4, 5, 6, 7.
- Its image S′ = {4, 6, 9, 10} has K(S′) = {0, 2, 4, 7, 9}. The imaged edge 56 is the only imaged edge, and the only edge with both ends outside K(S′). So j̄(S′) = 1 < 2 = 2x(S′).
- The pattern still has μ = 269/64 < 5 = k.

Both examples are cx-north-wren's (thread of t-c87780d955), rechecked with split_check.py's `rule_from_weights` and `h_of` [computation].

The logs list the (Ω) patterns by their longest O-run L, with the largest μ for each L [computation]:
- C₅ classes: μ ≤ 2 for L ≤ 3; the failures (17/8) are at L = 4 and L = 5.
- C₇ classes: the maximum is 3 = k for L = 2, 3, 4 and 7, and below k for L = 5 and 6 (23/8 and 47/16).
- 1 000 random C₉ rules: the maximum is 4 = k for L ≤ 6, and below k for L = 7, 8, 9 (117/32, 479/128, 493/128).
- 1 000 random C₁₁ rules: the maximum is 5 = k for L ≤ 4, and below k for L ≥ 5; 30 random C₁₃ rules stay below 6 at every L.

So the bound is attained in (Ω) at some patterns whose longest O-run has length 4 or more (C₇, C₉, C₁₁) [computation]. At those patterns, P3's per-unit count leaves each (A, A, B, B) unit with one out-of-K edge at its image, and the C₅ example shows that this can be all there is. So that count must be supplemented at those units. This says nothing about what other proofs must use. Two natural next steps:
- the alternating segments of a run, where an end-edge flip frees a whole length-3 window, as Lemma W (c) shows;
- the weights, through the fold and parity lemmas of NOTES.md §§4 and 6.

## 5. Computations [computation]

[omega_check.py](omega_check.py) imports [split_check.py](split_check.py) for the rules (integer weights, the exact arc DP, the genericity test). For every rule it visits every pattern with R = V and every split, and asserts:
- Lemma W (a)–(d) at every split and every O-edge inside K(S);
- for every pattern with exactly one O-edge, Theorem P1's statement split by split (|K| ≤ k + 1, and |K(S′)| ≤ k − 1 with K(S′) avoiding t, u, v, w);
- for every pattern with O a matching, each step of Theorem P2: steps 1 and 2 and 2|K| = n + j − j̄ at every split, step 3 for every pair, and Σ_S g(S) ≥ 0;
- for every pattern with an O-edge and no four consecutive O vertices, each step of Theorem P3:
  - step 1 for every unit;
  - the disjointness of step 2 at every image;
  - g even, j̄ ≥ 2x and g ≥ 2x − j − (j mod 2) at every split;
  - #units = Σ_S j(S) and Σ_S g(S) ≥ 0;
- μ ≤ k at every pattern for n ≥ 7, and at the patterns of P1–P3 for n = 5.

It reports the (Ω) patterns by their longest O-run, with the largest μ for each length. `--negative-control` demands |K(S′)| ≤ k − 2 in P1, j̄ ≥ 4X in P2 and Σ_S g(S) ≥ 2·#units in P3, and the run must fail.

| log | rules | R = V patterns | (Ω) patterns: one O-edge / O a matching / no four consecutive ones (P3) / all | Lemma W instances | failures | time |
|---|---|---|---|---|---|---|
| omega_c5_classes.log | 12 C₅ classes, with weights | 384 | 24 / 24 / 38 / 66 | 152 | 0 | <1 s |
| omega_c7_classes.log | 148 C₇ classes, with weights | 18 944 | 712 / 927 / 1 823 / 3 232 | 39 198 | 0 | 3 s |
| omega_c9_random.log | 1 000 random C₉ | 512 000 | 3 092 / 5 590 / 12 504 / 28 043 | 2 460 388 | 0 | 82 s |
| omega_c11_random.log | 1 000 random C₁₁ | 2 048 000 | 4 589 / 10 532 / 27 862 / 72 126 | 28 742 528 | 0 | 827 s |
| omega_c13_random.log | 30 random C₁₃ | 245 760 | 211 / 686 / 1 923 / 5 842 | 10 290 554 | 0 | 251 s |
| omega_c7_negative.log | the C₇ classes, --negative-control | 18 944 | as omega_c7_classes | 39 198 | 143 of 148 rules fail, rc 1 as required | 3 s |

The class weights are rules5_weights.json and rules7_weights.json (t-581992d587). `--rules` asserts that each vector rebuilds its stored class exactly. Random rules are split_check.py's `draw_rule` (three weight distributions). Times are wall times (the random runs on 3 workers) at load 12–16 on a shared 4-core host. `sh run_all.sh omega_c5_classes.log omega_c7_classes.log omega_c7_negative.log omega_c9_random.log omega_c11_random.log omega_c13_random.log` reruns them.
