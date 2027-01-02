# CONDITIONAL: deleting few vertices to reach h-perfect terminal graphs gives 1/√2

Task t-b390c1f279, BOUND part P3 of t-1f7bae3081. Paper only; no code.

**Result.** Delete a set X and restrict to the rest. Do not absorb X into Lemma 1.
- If every terminal graph becomes h-perfect after deleting at most εm vertices, the coefficient at retention q is at most 1/√(2−q) + ε√q (Theorem 1).
- Taking q ↓ 0 gives **limsup ℓ(N)/√N ≤ 1/√2 for every fixed ε > 0**, provided the hypothesis holds at a sequence of retentions q → 0. More generally it suffices that ε(q)·√q → 0.
- If the deletion set is only a fraction ε of the terminal graph, |X| ≤ ε|U|, the bound is f(ε) = (1 + √(1+16ε))/(2√2) → 1/√2 (Theorem 2).

The deletion hypothesis (DEL_ε) is the subject of parts P1, P2 and P4 of t-1f7bae3081. The 1/√2 conclusion also follows without that hypothesis from the stronger 0.63818 upper bound obtained by taking the density to zero in the random-sample theorem. See [He, Theorem 1.1 and §3, building on Yang, Theorem 1.3 and Lemma 4.7](../../upper-flat-components/NOTES.md#7-context-and-scope).

Labels: **[paper proof]** is proved here. **[cited: file §]** is proved in the named accepted file. **[open]** is not proved.

## 0. Setting and hypothesis

The chain is upper-push "From distance packing to the new coefficient" and "Explicit finite rows". Fix 0 < q < 1 and a target density k. The fixed-density outer cover and the final five-rule refinement give exp(o(m)) pairs (F, G), with m = √M. G is a graph on U ⊆ [M]∖F, |F| = o(m), and |F ∪ U| ≤ (2/k + o(1))m. [cited: upper-slope/NOTES.md §1, Theorem 2; upper-push/NOTES.md]
- The final level is L = ⌈m^{1/8}⌉. G has the terminal properties (T0)–(T4). [cited: terminal/NOTES.md §1]
- **G depends only on the pair, not on the retention.** The pairs come from deterministic queries on [M]. Retention keeps each site independently with probability q, and G_q is the retained induced subgraph. [cited: upper-push/NOTES.md, the paragraph "Fix 0<q<1 and √d(q)<k<1"]

Write c = c(q) = q/(2−q), the clique constant.

**(DEL_ε) at (q, k).** For all large m, every terminal graph G of the chain at (q, k) has a vertex set X = X(G) ⊆ U with |X| ≤ εm such that G − X is h-perfect.

**(DEL′_ε) at (q, k).** The same with |X| ≤ ε|U|.

X may depend on G, and so on the pair, but not on the retained set; §3 discusses this.

Facts used:
- **(H) h-perfect graphs.** On an h-perfect graph, every independent-set rule has the clique value at every π. This includes randomized rules: Σ_v w_v p_v²/c ≤ α_w at π ≡ q, for every w ≥ 0. [cited: oddcycle/OMEGA4.md §4 "Consequence"; cmax/NOTES.md Lemma 1d (randomized rules) and the "Perfect graphs" line (cliques)]
  - **Lean status.** [`HPerfectMarginals.lean`](../../../../ErdosSwarm/Erdos530Marginal/HPerfectMarginals.lean) checks the clique row (`sum_sq_marg_clique`) and (H) for G[Y], for a deterministic rule on U ⊇ Y at q = 1/K, K ≥ 2 (`sum_sq_marg_hPerfect`). The odd-cycle case is assumed there, as the hypothesis `OddCycleValue`; OMEGA4.md's computation for it is not Lean-checked.
- **(R) Restriction.** If f is a rule on G and Y ⊆ V, then g(Z, ω) = f(Z ∪ ω) ∩ Y is a randomized rule on G[Y] at π|_Y. Here Z = X_q ∩ Y, and ω = X_q ∖ Y is independent extra randomness. Also p_v^g = p_v^f for v ∈ Y. [cited: cmax/NOTES.md Lemma 1a]

## 1. Where the chain uses Lemma 1, and the loss on X at each use

Let I be the maximum independent set of G_q with ties broken by vertex order, the rule of Lemma 2, and let p_v = P(v ∈ I). Lemma 2 (upper-push (5)) uses Lemma 1 at constant c for this rule in exactly three places. [cited: upper-push/NOTES.md, proof of Lemma 2; terminal/NOTES.md §4]

| # | Use | What it needs |
|---|---|---|
| U1 | endpoint weights w_v = #{z : \|z−v\| ∈ A₀} | Σ_v w_v s_v² ≤ α_w(G), with s_v = p_v/√c. Combined with (6), α_w(G) ≤ 2\|A₀\| + 2V + D, this gives 2Σ_d (R(d)−1)₊ ≤ 2V + D |
| U2 | unit weights | Σ_v s_v² ≤ \|U\| |
| U3 | range | 0 ≤ s_v ≤ 1 |

Then the weighted sliding-window inequality gives (Σ_v p_v)²/(c(M+b)) ≤ 1 + (|U| + 2V + D)/b for every b > 0.

**Route A, absorbing X into Lemma 1. Valid but lossy [paper proof].** Write Y = U ∖ X. By (R) and (H), Σ_{v∈Y} w_v p_v² ≤ c·α_w(G[Y]) ≤ c·α_w(G). Since p_v ≤ q,

  Σ_v w_v p_v² ≤ c·α_w(G) + q²·w(X).                                    (A)

- At U1, w_v ≤ |U| because each z counts once. So the loss is ℓ = (q²/c)·w(X) ≤ q(2−q)·|X|·|U|.
  Under (DEL_ε) with |U| ≤ Am this is ≤ q(2−q)·εA·M = Θ(M).
  **This is the failing inequality for an o(M) loss: ℓ/M ≤ q(2−q)εA does not tend to 0 at fixed ε.**
  The loss enters (5) as D + ℓ. Optimizing b = βM in (M+b)(1 + λM/b), with λ = q(2−q)εA, gives Σ_v p_v ≤ √c·(1 + √λ + o(1))·m.
  This is a relative loss of √(q(2−q)εA). Since A ≈ 2/k and k ≍ √q, that loss is ≍ (ε²q)^{1/4}. It still tends to 0 as q → 0 at fixed ε, but Route B is sharper.
- At U2 there is no loss: s_v² ≤ q²/c = q(2−q) < 1 already gives Σ s_v² ≤ |U|. [cited: terminal/NOTES.md §4, Lemma R]
- At U3 there is no loss, for the same reason.

**Route B, restriction. No loss inside Lemma 2 [paper proof].** Run Lemma 2 on G[Y] for the randomized rule I ∩ Y.
- **Lemma 1 holds there at constant c.** By (R), I ∩ Y is a randomized rule on G[Y]. G[Y] = G − X is h-perfect, so (H) gives Σ_{v∈Y} w_v p_v² ≤ c·α_w(G[Y]) for every w ≥ 0. This covers U1 and U2 for G[Y].
  The mixture over ω can also be checked directly. For each fixed ω, Z ↦ f(Z ∪ ω) ∩ Y is a deterministic rule with marginals p^ω. Then p_v = E_ω p_v^ω, and Jensen gives Σ w (E p^ω)² ≤ E Σ w (p^ω)² ≤ c·α_w.
- **(6) holds for G[Y] with the same V and D.** An independent seed S of G[Y] is an independent seed of G. Its excess V_S is unchanged. Incidences S × (Y∖S) ⊆ S × (U∖S), so the same discarded set works after intersecting with S × (Y∖S). Hence α_w(G[Y]) ≤ 2|A₀| + 2V + D, with A₀ and w now computed from (s_v)_{v∈Y}. [cited: terminal/NOTES.md §1, (T3)–(T4), which are hereditary]
- **U2 and U3 hold** with |Y| ≤ |U|.

So Lemma 2 gives, with the same error terms,

  (Σ_{v∈Y} p_v)² / (c(M+b)) ≤ 1 + (|U| + 2V + D)/b.                     (B)

The **only loss is outside Lemma 2**: Σ_{v∈X} p_v ≤ q|X|. Hence

  E α(G_q) = Σ_{v∈U} p_v ≤ Σ_{v∈Y} p_v + q|X|.                            (B′)

## 2. The theorems and the order of limits

**Theorem 1 [paper proof].** Fix 0 < q < 1 and ε ≥ 0. Suppose that for every k > √c + qε, (DEL_ε) holds at (q, k). Then

  limsup_{N→∞} ℓ(N)/√N ≤ f_q(ε) := 1/√(2−q) + ε√q.

If this holds for a sequence q_j ↓ 0 at a fixed ε, then limsup ℓ(N)/√N ≤ inf_j f_{q_j}(ε) = **1/√2**. More generally it suffices to have (DEL_{ε_j}) at q_j with ε_j√q_j → 0.

Lean: [ConditionalDeletion.lean](../../../../ErdosSwarm/Erdos530Marginal/ConditionalDeletion.lean) proves the 1/√2 statement at retentions q = 1/K (`limsup_le_of_deletion`), **conditional** on a deletion hypothesis stated as the clique value outside X, which is what (H) gives when G − X is h-perfect; (H) is not used there. The unconditional constant stays √(2/3).

*Proof.* Take the limits in the order of upper-push.
1. Fix q and k > √c + qε.
2. Fix the window b = ηM. Let m → ∞. (|U| + 2V + D)/M → 0 uniformly over terminal graphs with |U| ≤ Am. [cited: upper-push/NOTES.md "From distance packing", with V + D = o(M) from upper-slope §1]
   So (B) gives Σ_{v∈Y} p_v ≤ √c·√(1+η)·(1+o(1))·m.
3. Let η → 0. (B′) and (DEL_ε) give E α(G_q) ≤ (√c + qε + o(1))·m, uniformly over the pairs.
4. Concentration is unchanged [cited: upper-push/NOTES.md; new-lever Proposition C1]. A surviving target of size ⌈km⌉ needs α(G_q) ≥ km − |F| = km − o(m). That exceeds the mean by Ω(m), so it has probability exp(−Ω(m)) per pair, by bounded differences for α(G_q) on ≤ Am sites.
   The union bound over exp(o(m)) pairs is smaller than the 1/(M+1) mass of the binomial mode N. So some host of N points has ℓ < km ≤ (k/√q)·√N. [cited: upper-push/NOTES.md, exact host-size argument]
5. Let k ↓ √c + qε. This gives coefficient (√c + qε)/√q = 1/√(2−q) + ε√q.
6. Last, take the infimum over q. Each q gives a valid upper bound on the limsup.
   1/√(2−q) ↓ 1/√2 and ε√q → 0 as q → 0, so the infimum is 1/√2 (not attained). ∎

**Lean status of Theorem 1.** [CliqueTight.lean](../../../../ErdosSwarm/Erdos530Marginal/CliqueTight.lean) proves the h-perfect case at q = 1/K → 0 (`limsup_le_of_deletion_hPerfect`) with no odd-cycle hypothesis, and more generally when the clique rows suffice inside the box [0, q(2−q)]^V after deleting ε_K·m vertices, ε_K/√K → 0 (`limsup_le_of_deletion_cliqueTight_box`). The deletion hypothesis itself is still **[open]**.

**Which leaves matter.** [LARGE_LEAF](LARGE_LEAF.md) shows that, as q = 1/K → 0, the hypothesis is only needed for leaves with |U| ≥ δ√K·m, for each fixed δ > 0. [DeletionTarget.lean](../../../../ErdosSwarm/Erdos530Marginal/DeletionTarget.lean) proves in Lean that only leaves whose live set contains K pairwise disjoint Sidon sets S₁, …, S_K, each independent in G, with Σ|S_i| ≥ √(K/2)·m are needed (`limsup_le_of_deletion_disjoint_sidon`). Such a leaf has |U| ≥ √(K/2)·m, and one S_i has at least m/√(2K) sites. Reason: if the largest independent Sidon set among the retained sites has mean above m/√(2K), then the classes of some K-colouring of U contain such sets with total size above √(K/2)·m. [DenseTarget.lean](../../../../ErdosSwarm/Erdos530Marginal/DenseTarget.lean) adds that, in such a leaf, only sets W of more than δ√K·m sites, each with more than K/2 − 1 neighbours in W, need deletions, so only leaves whose degrees add up to more than (δ/4)K√K·m matter (`limsup_le_of_deletion_sidon_edges`).

*Scale check.* In the trivial case X = U, (DEL_ε) holds with ε = |U|/m ≤ 2/k + o(1). With k ≍ √q, ε√q is then a constant, and Theorem 1 gives nothing new, as it should. A fixed ε is a genuine hypothesis because the mean E α(G_q) is of order √q·m, while the retained part of X is only of order qεm.

**Theorem 2 (relative deletion) [paper proof].** Fix q. Suppose that for every k > k*(q, ε), (DEL′_ε) holds at (q, k), where

  k*(q, ε) = (√c + √(c + 8qε))/2,

the positive root of k² = √c·k + 2qε. Then the coefficient is at most

  k*/√q = (1/√(2−q) + √(1/(2−q) + 8ε))/2.

At q → 0 this becomes **f(ε) = (1 + √(1+16ε))/(2√2) = (1/√2)(1 + 4ε + O(ε²))**.

*Proof.* As in Theorem 1, but now |X| ≤ ε|U| ≤ ε(2/k + o(1))m [cited: upper-slope/NOTES.md §1, Theorem 2: containers for density k have size ≤ (2/k + o(1))m].
So step 3 gives E α(G_q) ≤ (√c + 2qε/k + o(1))m. The concentration step needs k > √c + 2qε/k, that is, k > k*. Letting k ↓ k* and dividing by √q gives the bound. The expression increases in q, so the infimum is the limit as q → 0. ∎

**Joint condition on ε and q, explicitly.** The loss on X is q|X| on the mean. It must be compared with the mean scale √c·m ≍ √q·m, not with qm.
- Theorem 1 needs |X| = o(m/√q), that is, ε(q)√q → 0, with m → ∞ first.
- Theorem 2 needs ε → 0 at any rate, independent of q.
- Choosing q = q(ε) is therefore not needed for Theorem 1: any q → 0 works.
- If (DEL) is known only at q ≥ q₀, the best bound is f_{q₀}(ε).

**Corollary [paper proof].** If every terminal graph (at every q and k > 1/√(2−q)) becomes h-perfect after deleting o(m) vertices, then limsup ℓ(N)/√N ≤ 1/√2. The o(m) may be non-uniform in q.

*Weaker hypotheses that suffice [paper proof, same proof].*
- "h-perfect" can be replaced by any hereditary class on which every rule has the clique value. Examples are the class of cmax/NOTES.md and antihole/NOTES.md (clique-sums with C₅, C₇, W₅, C̄₇) [cited there]. In fact it suffices that the single restricted rule I ∩ Y satisfies (C_Γ) of terminal/NOTES.md §4 on G[Y].
- Deleting edges instead of vertices is **not** covered [open]. I is still a rule on G − E′, and Lemma 1 there gives Σ w p² ≤ c·α_w(G − E′). But α_w(G − E′) can exceed α_w(G), and (6) bounds only seeds that are independent in G.

## 3. Can X depend on the retention?

**The chain needs X = X(G), fixed before retention, and (DEL_ε) as stated gives exactly that [paper proof].**
- (R) needs a fixed vertex set Y. The randomness ω = X_q ∖ Y must be independent of Z = X_q ∩ Y. Both hold when Y is a function of G alone.
- (6) and the sliding window are statements about one fixed graph G[Y].
- G itself is a function of the pair (§0), so "every terminal graph has an X" yields such an X.

**A retention-dependent X(X_q) is not covered [open].** Suppose only that each retained graph G_q becomes h-perfect after deleting X(X_q), with |X(X_q)| ≤ εm.
- Then I ∖ X(X_q) is not a rule on a fixed graph, and Lemma 2's distance count is no longer over a fixed G[Y].
- A sufficient repair is X(X_q) ⊆ X₀(G) with |X₀| ≤ ε′m deterministic, which is just (DEL_{ε′}).
- No weaker repair is proved here.

## 4. What fixed ε gives numerically

Values are computed from the closed forms above and rounded up to five decimals [paper proof of the formulas; decimals by direct evaluation].

| ε | Theorem 1 (\|X\| ≤ εm), q → 0 | Theorem 1 at q = 1/64 | Theorem 1 at q = 1/1024 | Theorem 2 (\|X\| ≤ ε\|U\|), q → 0 | Theorem 2 at q = 1/64 |
|---:|---:|---:|---:|---:|---:|
| 10⁻³ | 0.70711 | 0.71002 | 0.70732 | 0.70993 | 0.71270 |
| 10⁻² | 0.70711 | 0.71114 | 0.70760 | 0.73435 | 0.73703 |

- Under Theorem 1, a fixed ε costs only ε√q at retention q. Even ε = 10⁻² at q = 1/64 gives 0.7112, far below √(2/3) ≈ 0.81650.
- Under Theorem 2, the bound beats √(2/3) exactly when ε < ((2√2·√(2/3) − 1)² − 1)/16 ≈ 0.0447.

These numbers are conditional on (DEL_ε) and give no finite row. A finite row would also need the explicit error budget of upper-push "Explicit finite rows" (with A = 2/k + o(1) replaced by its finite value) and an explicit deletion bound. The unconditional constant stays √(2/3).
