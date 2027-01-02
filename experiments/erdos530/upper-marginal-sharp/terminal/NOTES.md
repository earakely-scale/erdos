# (C_max) attack B: what the terminal graphs of #530 allow

Task t-847ae0609d. It runs in parallel to t-656776cb65 (class extensions in `../antihole/NOTES.md`, accepted at 49dc102f).
The open core is (C_max) of [../NOTES.md §9](../NOTES.md): every maximum rule has the clique value Σ_v w_v p_v²/c_v ≤ α_w(G).
The task's amended criteria (thread of t-fa0d1ade0c and founder's 39857) accept a precise obstruction plus a census in place of a proof.

**Status.**
1. **Obstruction [proved].** The terminal properties the chain proves, (T1)–(T4) in §1, place no local restriction. Every finite graph H occurs, as Θ(m) disjoint copies on a Sidon set, in a graph with all of them, at the chain's own parameters (§2, Proposition U). (C_max) adds over components (Lemma A). So (C_max), or Lemma 1 at any constant, on the class (T1)–(T4) defines is *equivalent* to the same statement for all finite graphs (Corollary U).
2. **The dividing line is the edge-origin lemma (T5)** (§3). The Sidon construction satisfies (T1)–(T4), but it is **not** shown to satisfy (T5): a refinement run on a Sidon host has no additive constraint, so its terminal graph has no edges. The obstruction says that *these properties alone* cannot restrict the class. It does **not** say that real terminal graphs are unrestricted.
3. **Census [exact computation, sampled targets]** (§5). Runs of the paper's lexicographic refinement (the five rules of upper-canonical-deletion §1 with the ordinary thresholds L, L, L², L², L³, as `refine_sim.py` runs them) on small hosts output terminal graphs with induced C₅, C₇ and C₉ (so they are imperfect) and induced claws, and some lie outside the class 𝒢 where (C_max) is proved. In 140 runs (5 hosts, L = 3–6), 29 terminal graphs are imperfect (exact; 27 of them have an induced C₅, C₇, C₉ or C̄₇), none has an induced W₅ or C̄₇, and 27 have a K₄ minor. The census's only candidate exclusion, Hypothesis H (no induced W₅ or C̄₇), is **false** for the paper's lexicographic refinement: cx-brisk-tern's hosts with M = L¹⁶ give a W₅ component at L = 6 and a C̄₇ component at L = 5 (§5, `h_counterexample.py`). Under the thresholds of the Lean limsup proof (`Thresholds.final`), both hosts and all 140 census inputs stop at once with empty graphs (§3, §5).
4. **#530 upper bound from this method, √(2/3) ≈ 0.8165** (§6). Nothing here is a proof of (C_max) on any new graph.

The 1/√2 target in §6 is already implied by the stronger 0.63818 upper bound from random samples. This leaves the question about maximum rules on terminal graphs intact. See [He, Theorem 1.1 and §3, building on Yang, Theorem 1.3 and Lemma 4.7](../../upper-flat-components/NOTES.md#7-context-and-scope).

Labels:
- **[proved]**: paper proof here.
- **[cited]**: proved in the linked accepted note.
- **[exact check]**: `universal_check.py`, standard library only, log `universal_check.log` (Part D imports `refine_sim.refine`).
- **[exact computation]**: `refine_sim.py`, standard library only, integer arithmetic, log `refine_sim.log`.
- **[conjecture]**: suggested by the census, not proved.

## 1. The terminal properties the chain proves

The #530 chain ([upper-push](../../upper-push/NOTES.md), Lemma 2, "Explicit finite rows") runs one final five-rule refinement ([upper-canonical-deletion §1](../../upper-canonical-deletion/NOTES.md)) on an outer container. It then uses only the properties below of each output graph G on U ⊆ [M]∖F.

Parameters (upper-push, "Explicit finite rows", from [upper-slope §1](../../upper-slope/NOTES.md)):
- m = √M and w = m^{1/16};
- outer container size n ≤ n₀ = Am with A = 24. This is the explicit finite-row cap (upper-push "Explicit finite rows", seed density 0.10). The general limsup argument of upper-push (its fixed-density cover at target density k, with terminal graphs on O_k(m) sites) uses a cap A that depends on the target density. The obstruction of §2 works the same way for any fixed cap;
- final level L = ⌈m^{1/8}⌉ = ⌈w²⌉ (so L ≤ 2w²).

| | Property of the terminal pair (F, G on U) | Source | Bound at the chain's parameters | Value on G_H (§2) |
|---|---|---|---|---|
| (T0) | \|U\| ≤ n₀ and the record \|F\| is o(m) | outer packing, upper-push "Explicit finite rows"; record bound, upper-slope §1 | \|U\| ≤ 24m; \|F\| ≤ 12n/L | \|U\| ≤ \|P\| ≤ m + O(m^{1/2}); F = ∅ |
| (T1) | Maximum graph degree < L | rule 1 is ineligible at termination (upper-canonical-deletion §1) | Δ(G) < ⌈m^{1/8}⌉ | Δ(H), a constant |
| (T2) | At most Q₄ additive 4-sets on U contain no graph edge | active-quadruple and stored-triple degree bounds at termination (upper-canonical-deletion §1, upper-slope §1) | Q₄ = n₀L³ ≤ 8Aw²² = 192·m^{11/8} | 0 (U has no additive 4-set) |
| (T2′) | At most P_3 ordered progressions v + w = 2a on U | Cauchy–Schwarz on the energy count (upper-slope §1) | 1040·w²⁵ | \|U\|: only the diagonal v = w = a (U is Sidon) |
| (T3) | Every independent seed S has excess V_S = Σ_{d>0}(r_S(d)−1)₊ ≤ V and sum / nonzero-difference multiplicities ≤ J | upper-slope §1, [upper-deletion-sharper §2](../../upper-deletion-sharper/NOTES.md) | V = 4Q₄ ≤ 768·m^{11/8}; J = 12w⁴ = 12m^{1/4} | V_S = 0; multiplicities ≤ 2 |
| (T4) | For every independent S, after discarding ≤ D incidences of S × (U∖S), the distances avoid the positive differences of S and have multiplicity ≤ 2 | packing (1) of upper-slope §1, H = m^{3/4} | D/M ≤ 96A³w⁻⁴ + 2A(w⁻¹⁴ + 3600w⁻¹⁰ + 8w⁻²) + 48·1040·w⁻⁷ + 800A·w⁻¹⁰ = O(m^{−1/8}) | D = 0 |

All of V, D and Q₄ are o(M) = o(m²), which is all the sliding-window step (5) of upper-push uses.

A fifth property holds for real outputs, but the chain never uses it:
- **(T5) edge origin [proved].** Every graph edge is of one of two kinds. This is read off the rule table.
  - (a) A *heavy pair*: a "No" answer of rule 2 (a pair in ≥ L forbidden triples) or of rule 4 (a pair in ≥ L² active quadruples).
  - (b) A *record pair*: the complement of the recorded set inside an additive constraint. Rule 4 "Yes" inserts {c, e} with {f₁, f₂, c, e} an additive quadruple and f₁, f₂ ∈ F. Rule 3 "Yes" inserts {a, b} with {v, a, b} a forbidden triple, v ∈ F. Forbidden triples come only from rule 5 "Yes", so {v, a, b} completes to an additive quadruple {v′, v, a, b} with v′ ∈ F.
  - So a record pair {c, e} satisfies c + e ∈ F + F (sum type) or |c − e| ∈ (F − F)₊ (difference type). Rules 1 and 5 insert no edges.
  - `refine_sim.py` asserts (T5) for every edge of every terminal graph it computes.

𝒯 denotes the graphs with (T0)–(T4) at the parameters above.

## 2. The obstruction: (T0)–(T4) allow every local structure

**Lemma A (additivity) [proved; exact check, Part A].** Let G = G₁ ⊔ G₂ (no edges between them). Then (C_max) holds for G at π iff it holds for G₁ and G₂ at the restrictions of π. The same holds for the clique value of any fixed product rule f = f₁ × f₂.

*Proof.*
- A maximum-cardinality independent set of X = X₁ ⊔ X₂ is exactly a union of maximum-cardinality sets of X₁ and X₂. So α_a^max(X) = α_a^max(X₁) + α_a^max(X₂), and E α_a^max adds, since the retained sets X₁, X₂ are independent.
- STAB(G) = STAB(G₁) × STAB(G₂), because a vector is a convex combination of stable sets of G₁ ⊔ G₂ iff both restrictions are (take the product of the two mixing distributions). So Ψ(a) = max_{x ∈ STAB} Σ a_v√(c_v x_v) splits as Ψ₁(a₁) + Ψ₂(a₂).
- (⇐) Add the two inequalities.
- (⇒) Take a = (a₁, 0). Then E α_{(a₁,0)}^max(G) = E α_{a₁}^max(G₁) + 0 and Ψ((a₁, 0)) = Ψ₁(a₁).
- For a product rule the marginals restrict, α_w adds and Σ_v w_v p_v²/c_v splits.

∎

**Proposition U (universality) [proved; exact check, Part U].** Fix a finite graph H. Let P ⊆ [M] be a Sidon set: Erdős–Turán's P = {2pk + (k² mod p) + 1 : 0 ≤ k < p} has |P| = p for M = 2p², and Singer's theorem gives |P| ≥ (1 − o(1))m in general. Tile P by k = ⌊|P|/|H|⌋ disjoint copies of H, with no edges between copies, and call the result G_H (F = ∅, U = the tiled part of P). Then G_H ∈ 𝒯 at the parameters of §1 as soon as m^{1/8} > Δ(H), and α(G_H) = k·α(H).

*Proof.* Take the rows of the table in §1 in turn.
- (T0): |U| ≤ |P| ≤ √M + O(M^{1/4}) ≤ 24m (Erdős–Turán's upper bound for Sidon sets in [M]), and F = ∅.
- (T1): Δ(G_H) = Δ(H) < L.
- (T2), (T2′): P is Sidon, so U has no additive 4-set and no progression v + w = 2a with v ≠ w. The ordered count in (T2′) is therefore |U|, from the diagonal v = w = a, and |U| ≤ 24m ≤ 1040·w²⁵.
- (T3): every S ⊆ P is Sidon, so V_S = 0. Each sum and each nonzero difference has at most 2 ordered representations, and 2 ≤ J.
- (T4): if u − v = u′ − v′ > 0 with u, v, u′, v′ ∈ P, then u + v′ = u′ + v, so {u, v′} = {u′, v}, and u ≠ v forces (u, v) = (u′, v′). So each positive distance occurs for exactly one pair of U. Cross distances therefore have multiplicity 1 and avoid the differences of S, with nothing discarded: D = 0.
- The copies are the components, so α(G_H) = k·α(H).

∎

`universal_check.py` (Part U) checks the exact counts for p = 101. The graphs H are C₅, the 5-wheel, C̄₇, Petersen, the claw K₁,₃ and C₉. The log has every count.
- At M = 2p² = 20402 itself, L = ⌈M^{1/16}⌉ = 2, and every one of these H has Δ(H) ≥ 2, so (T1) fails there.
- The check therefore places P ⊆ [1, 20402] inside the ambient interval [1, M_amb] with M_amb = 6¹⁶, where L = 6. It asserts Δ(H) < 6 for all six graphs.
- The counts for (T2)–(T4) are 0 (and |U| diagonal progressions for (T2′)), whatever the ambient. Only (T1) and (T0) depend on M, and (T0) holds trivially.
- A finite instance cannot show the asymptotic size k = Θ(m). That part of Proposition U rests on the Sidon sets of size (1 − o(1))m above.

**Corollary U [proved].** Fix a constant c(q). Each of the following two rule families gives an equivalence of its own:
- (max) every G ∈ 𝒯 (for all large m) satisfies Lemma 1 at constant c(q) for **every maximum rule** and all w ≥ 0 ⟺ every finite graph does;
- (lex) every G ∈ 𝒯 (for all large m) satisfies Lemma 1 at constant c(q) for the lexicographic maximum rule under **every vertex order** and all w ≥ 0 ⟺ every finite graph does.

At c = q/(2−q), the right side of (max) is (C_max) at π ≡ q. The (lex) statement is only about some maximum rules, and the two families differ on single graphs: on the 4-cycle 0–1–2–3–0 at q = 1/2 with a = (4, 3, 1, 3), the best maximum rule has expected a-weight 4, while the best of all 24 lexicographic orders gives 63/16 (exact check, Part O; cx-brisk-tern, review 40367). So (lex) is not identified with (C_max). A fixed q gives only this homogeneous statement. If the right side of (max) holds at c = q/(2−q) for all small q, the blow-up identity ([../NOTES.md §3](../NOTES.md)) gives (C_max) at every heterogeneous π. That step lets q → 0 with clique sizes n_i ≈ t_i/q, so it uses the homogeneous statement at q tending to zero.

*Proof.*
- In each family, ⇐ is trivial.
- (max) ⇒: given H, a maximum rule f on H and w, run f on every copy of G_H. This product rule is a maximum rule of G_H, and Lemma A transfers the inequality back to H.
- (lex) ⇒: given H and an order of H, order G_H copy by copy. Restricted to one copy, the lexicographic rule on G_H is the lexicographic rule of H under that order, so it is a product rule, and Lemma A transfers the inequality back to H. The transfer stays inside the family: a lexicographic rule of H gives a lexicographic rule of G_H.
- A blow-up of H is again a finite graph with bounded degree, so the same applies to it.

∎

So **attack B cannot succeed from (T0)–(T4) at the level of Lemma 1**. On 𝒯, Lemma 1 at the clique constant, or at any constant κq with κ < 2/3, is exactly as hard as for all graphs.

## 3. The dividing line: the edge-origin lemma (T5)

**G_H is not shown to satisfy (T5), and a Sidon host gives no edges [proved].** Suppose the whole host C of a refinement run is a Sidon set.
- C has no additive 4-set. So no quadruple is ever active, rule 5 never fires, the triple family stays empty, and rules 2–4 are never eligible.
- The graph starts empty and only rules 2–4 insert edges, so rule 1 is never eligible either.
- The run stops at once with F = ∅, U = C and **no edges**.

So the Sidon padding of §2 is not a refinement output on its own host. Every edge of a real output needs an additive constraint of the host: a heavy pair or a record pair, as in (T5).

Proposition U is therefore a statement about the *abstract* properties (T0)–(T4): **those properties alone cannot restrict the class**. It does **not** show that the terminal graphs of actual runs are unrestricted.

**The paper's lexicographic refinement does output prescribed graphs on non-Sidon hosts [exact computation for W₅ and C̄₇; general H by cx-brisk-tern's proof sketch, thread entry 40355].** cx-brisk-tern's construction adds to a core {1, 2, 4, …, 2^{h−1}} carrying H, for each wanted edge {a, b}, L² helper rows {x, x + b − a}, with Sidon high digits so that every additive 4-set is a rectangle of two rows with equal difference, and puts the last site at M = L¹⁶ (so L = M^{1/16} = m^{1/8}, the chain's level). Run on this host, `refine_sim.refine` makes every wanted pair heavy (L² active quadruples), answers rule 4 "No" on it, removes no vertex, and stops with F = ∅, U = C and edge set exactly E(H): the edges are heavy pairs, so (T5) holds.
- `h_counterexample.py` (log `h_counterexample.log`, 7 s) checks this exactly for H = W₅ at L = 6 (727 sites, 721 isolated) and H = C̄₇ at L = 5 (708 sites, 701 isolated), for the empty target and for the nonempty Sidon target formed by the helper sites.
- For a fixed H the sketch gives the same for all large L (the helper sites are O_H(L⁶) ≤ L¹⁶). With Lemma A this would make (C_max) on the outputs of the paper's lexicographic refinement, at the chain's level, equivalent to (C_max) for all finite graphs; we state that only for the sketch, and check only the two instances.
- **Scope: ordinary lexicographic thresholds only (cx-brisk-tern, review 40494).** `refine_sim.refine` runs the rules with the ordinary thresholds L, L, L², L², L³ and the lexicographic query order. The Lean limsup proof uses `Thresholds.final L` = (L, 2L, 8L², 16L², 1024L³) instead (`ErdosSwarm/Erdos530Marginal/TerminalBudgetA.lean:164`, `ErdosSwarm/Erdos530Gap93/Data.lean:48–50`). A run starts with no edges and no triples, so only rules 4 and 5 can fire first. Rule 4 there needs 16L² active four-sets through a pair. The two hosts have maximum pair loads 36 and 25, below 16·6² = 576 and 16·5² = 400, and maximum vertex loads 180 and 100, below rule 5's 1024L³. So under the formal rules both hosts stop at once with empty graphs, for every target. The same abstract obstruction (§2) still applies to the caps of §1.
- **Open: reachability.** These hosts are inputs to the last refinement step. Whether the earlier outer-container stages of the chain can hand it such a host (or one producing another (C_max)-hard component) is not settled here.

## 4. What the chain actually needs

Lemma 2 of upper-push uses Lemma 1 only through one inequality.
- Put s_v = p_v/√c and R(d) = Σ_{v−u=d} s_u s_v.
- Let A₀ = {d > 0 : R(d) > 1}, and let Γ be the multigraph on U formed by all pairs at distances in A₀. Then deg_Γ(v) = w_v, the endpoint weight.
- The chain needs only

  **(C_Γ)  2 Σ_{uv ∈ Γ} p_u p_v ≤ c·α_{deg_Γ}(G)**,

  which then combines with α_{deg_Γ}(G) ≤ 2|A₀| + 2V + D (packing).
- Lemma 1 at constant c implies (C_Γ) by 2p_up_v ≤ p_u² + p_v².
- Unit weights enter only through Σ s_v² ≤ |U|, which already follows from s_v² ≤ q²/c < 1 (exact check, Part R).

- **Lemma R [proved; Part R].** On the graphs G_H of §2, Γ = ∅. Every distance has a single pair, so R(d) = s_us_v ≤ q²/c < 1, both for c = q/(2−q) (since q(2−q) < 1) and for c = d(q) (since 3q < 2 + q³ ⟺ (1−q)²(q+2) > 0). So the chain never applies Lemma 1 with a nonzero weight on these graphs, and a failure of (C_max) on H placed there would not affect the #530 limit.
- **Doubling can make (C_Γ) as strong as unit-weight Lemma 1 [proved; exact check, Part D].** Let G′ = G + t be a translate of G with no edges between G and G′. Write D(G) for the positive differences of the vertex set of G, and assume **t ∉ D(G) and 2t ∉ D(G)**. Suppose t is the only distance in A₀. Then Γ is the matching v ↔ v + t and deg_Γ ≡ 1. For the product rule, (C_Γ) on G ⊔ G′ reads 2Σ_v p_v² ≤ c·2α(G).
  - The pairs at distance t in G ∪ G′ are the matching, pairs inside G or inside G′ (needs t ∈ D(G)), and pairs (u + t, v) with u, v ∈ G and v − u = 2t (needs 2t ∈ D(G)). So the hypothesis is needed.
  - Without it the claim fails (cx-brisk-tern, review 40060). Take the edgeless G on {1, 3}, t = 1 and q = 1/4. Then c = 1/7, and R(1), R(2), R(3) are 21/16, 7/8, 7/16. The one heavy distance 1 gives Γ = the path 1–2–3–4, not a matching, because 2t = 2 ∈ D(G).
- **Lemma T [proved; exact check, Part T].** (T2) excludes a translate family from 𝒯 when **C(k,2)·#nonedges(H) > Q₄**.
  - Take copies x_j + h (j = 1…k) of one non-complete pattern H on positions h.
  - Every non-edge {i, l} of H and every pair j ≠ j′ give the edge-free additive quadruple {x_j+h_i, x_j+h_l, x_{j′}+h_i, x_{j′}+h_l}. Its pair sums agree, the two in-copy pairs are non-edges and no edges cross copies.
  - So there are at least C(k,2)·#nonedges(H) edge-free quadruples. That is Θ(M) for k = Θ(m) copies of a fixed H, far above Q₄ = O(m^{11/8}).
  - Part T checks the count exactly: 23 translates of C₅ give 1265 = C(23,2)·5.
  - For a single doubling (k = 2) of G on n vertices with Δ(G) < L, #nonedges(G) ≥ C(n,2) − n(L−1)/2. So (T2) excludes it once n ≥ 20·m^{11/16} and m is large, since then C(n,2) − n(L−1)/2 ≥ 200m^{11/8} − O(m^{13/16}) > 192m^{11/8} ≥ Q₄.
  - **(T2) does not exclude doublings of small graphs.** {1, 3, 8} and its translate by 20 have exactly 3 additive quadruples, all edge-free. They are an edgeless terminal output of the refinement for every L = 3, …, 8 (Part D, computed with `refine_sim.refine` for the empty target and three Sidon targets). So Lemma T rules out only translate families with C(k,2)·#nonedges(H) > Q₄. Whether (C_Γ) on 𝒯 is weaker than unit-weight Lemma 1 stays open.
- **Lemma Q (what (T2) forces at one distance) [proved].** Fix d. Let Π be a family of r pairwise vertex-disjoint *non-edge* pairs {u, u+d} ⊆ U.
  - Two of them form the additive quadruple {u, u+d, v, v+d}, since u + (v+d) = (u+d) + v. The two pairs are non-edges, so the quadruple has a graph edge only if an edge joins the two pairs.
  - The two endpoints of a pair have at most 2(L−1) neighbours in total (T1), and the pairs of Π are disjoint. So a pair is joined to at most 2(L−1) others, and at most (L−1)r pairs of pairs are joined.
  - So at least C(r,2) − (L−1)r of the quadruples are edge-free. An additive 4-set {a<b<c<e} with a+e = b+c splits into two equal-distance pairs in at most two ways ({a,b},{c,e} and {a,c},{b,e}). Hence
    Σ_d (C(r_d,2) − (L−1)r_d)₊ ≤ 2Q₄,
    where r_d is the size of the largest such family at distance d.
  - For r ≥ 4L the summand is ≥ r²/4. So the distances with r_d ≥ 4L carry at most Σ r_d ≤ Σ r_d²/(4L) ≤ 2Q₄/L = O(m^{5/4}) = o(M) such pairs in total.
  - In words: up to o(M) pairs in total, each distance has fewer than 4L disjoint non-edge pairs.
  - A heavy distance (R(d) > 1) needs more than 1/(q(2−q)) pairs, a constant. Since L → ∞, Lemma Q does **not** force heavy distances to consist of graph edges. It only bounds the largest family of pairwise disjoint non-edge pairs at such a distance by 4L, outside o(M) pairs in total. It says nothing about which of the remaining pairs of pairs are joined.

So a successful attack B has to use (T2) through Lemma Q, or (T5), rather than the local graph structure. **(C_Γ) on terminal graphs is open.**

## 5. Census of actual terminal graphs [exact computation]

`refine_sim.py` runs the five rules of upper-canonical-deletion §1 exactly, as stated there:
- lexicographic query order, first eligible rule;
- links taken from the pre-query state;
- triples dropped when they contain a new edge;
- answers given by a Sidon target I ("yes" iff the queried vertex or pair lies in I).

After each run it asserts:
- the invariants: I ⊆ F ∪ U, and I ∩ U is independent and contains no stored triple;
- termination with maximum degree < L;
- (T5) for every edge.

It then counts the induced copies of the listed subgraphs in the terminal graph G.

**Parameters (all in the log header lines).**
- Hosts C ⊆ [1, span], a uniform random n-subset at density q = n/span, from `random.Random(530)`:
  - 40 of [1,80] (q = 1/2);
  - 60 of [1,150] (q = 2/5);
  - 80 of [1,240] (q = 1/3);
  - 100 of [1,400] (q = 1/4).
- The interval [1,50] (q = 1).
- Targets per host: the empty target, plus 6 greedy Sidon targets (random insertion orders from the same generator). Each is asserted Sidon.
- Levels L = 3, 4, 5, 6 with thresholds L, L², L³ as in the rule table. The chain's own L = ⌈m^{1/8}⌉ is 2 for every host here, so L is a free parameter in the census.
- **Scope (review 40494).** These are the ordinary thresholds of the paper's lexicographic refinement (Lean's `Thresholds.ordinary L`). Under the final thresholds `Thresholds.final L` of the Lean limsup proof (§3), all 140 census inputs stop at once with empty graphs (cx-brisk-tern, review 40494). So the census describes the paper's lexicographic refinement only.
- Patterns:
  - induced holes C₄, C₅, C₆, C₇, C₉;
  - the claw K₁,₃;
  - the 5-wheel W₅ (needs degree 5, so L ≥ 6);
  - C̄₇ (4-regular, so L ≥ 5).
  - "Imperfect" is decided **exactly**. A graph is perfect iff every clique-cutset atom is, and the atom test searches chordless odd cycles and odd antiholes of every length up to the atom's size. So a run is imperfect iff it has an atom outside 𝒢 or an atom equal to C₅ or C₇: `bool(bad or kinds['C5'] or kinds['C7'])`, as cx-brisk-tern proposed (review 40060).
  - "Listed obstruction" means one of the searched patterns, an induced C₅, C₇, C₉ or C̄₇, is found. It is a lower count: an imperfect graph can have none, as in the two sampled runs below, whose shortest odd hole has 11 vertices and which have no C̄₇. (A long shortest odd hole alone does not exclude a listed obstruction: C₁₁ ⊔ C̄₇ has shortest odd hole C₁₁ and a listed antihole.)
  - 𝒢 is the class of [../cmax/NOTES.md, Corollary 3](../cmax/NOTES.md): every component splits along clique cutsets into perfect atoms, C₅ and C₇. (C_max) is proved on 𝒢 for every rule at every π. Membership is decided exactly.

**Results** (from `refine_sim.log`; "a/b" = runs with an induced copy / total induced copies over the runs; the last four columns count runs):

| host (q) | L | distinct G | max deg | C₄ | C₅ | C₆ | C₇ | C₉ | claw | W₅ | C̄₇ | listed obstruction | imperfect (exact) | outside 𝒢 | K₄ minor |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| random 40 of [1,80] (1/2) | 3 | 7/7 | 2 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| random 40 of [1,80] (1/2) | 4 | 7/7 | 3 | 3/5 | 2/2 | 1/1 | 1/1 | 1/1 | 4/17 | 0/0 | 0/0 | 3 | 3 | 1 | 0 |
| random 40 of [1,80] (1/2) | 5 | 6/7 | 4 | 3/9 | 1/2 | 0/0 | 0/0 | 0/0 | 3/22 | 0/0 | 0/0 | 1 | 1 | 1 | 0 |
| random 40 of [1,80] (1/2) | 6 | 2/7 | 0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| random 60 of [1,150] (2/5) | 3 | 7/7 | 2 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| random 60 of [1,150] (2/5) | 4 | 7/7 | 3 | 4/5 | 0/0 | 1/1 | 0/0 | 0/0 | 6/23 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| random 60 of [1,150] (2/5) | 5 | 7/7 | 4 | 5/9 | 2/2 | 3/4 | 1/1 | 2/5 | 7/65 | 0/0 | 0/0 | 4 | 5 | 3 | 1 |
| random 60 of [1,150] (2/5) | 6 | 7/7 | 5 | 4/56 | 1/8 | 1/5 | 1/3 | 2/5 | 4/178 | 0/0 | 0/0 | 2 | 2 | 2 | 3 |
| random 80 of [1,240] (1/3) | 3 | 7/7 | 2 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| random 80 of [1,240] (1/3) | 4 | 7/7 | 3 | 1/1 | 0/0 | 0/0 | 0/0 | 0/0 | 6/19 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| random 80 of [1,240] (1/3) | 5 | 7/7 | 4 | 3/5 | 2/2 | 1/1 | 1/1 | 0/0 | 7/69 | 0/0 | 0/0 | 2 | 2 | 1 | 2 |
| random 80 of [1,240] (1/3) | 6 | 7/7 | 5 | 6/9 | 3/7 | 4/17 | 4/10 | 3/13 | 7/123 | 0/0 | 0/0 | 4 | 4 | 4 | 4 |
| random 100 of [1,400] (1/4) | 3 | 7/7 | 2 | 1/1 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| random 100 of [1,400] (1/4) | 4 | 7/7 | 3 | 1/1 | 0/0 | 0/0 | 0/0 | 0/0 | 6/16 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| random 100 of [1,400] (1/4) | 5 | 7/7 | 4 | 4/14 | 1/2 | 1/2 | 2/6 | 1/1 | 7/98 | 0/0 | 0/0 | 2 | 3 | 3 | 3 |
| random 100 of [1,400] (1/4) | 6 | 7/7 | 5 | 7/40 | 5/30 | 6/36 | 4/61 | 5/90 | 7/471 | 0/0 | 0/0 | 6 | 6 | 6 | 6 |
| interval [1,50] (1) | 3 | 7/7 | 2 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| interval [1,50] (1) | 4 | 7/7 | 3 | 1/1 | 0/0 | 0/0 | 0/0 | 0/0 | 2/3 | 0/0 | 0/0 | 0 | 0 | 0 | 0 |
| interval [1,50] (1) | 5 | 7/7 | 4 | 2/45 | 0/0 | 1/11 | 0/0 | 0/0 | 4/110 | 0/0 | 0/0 | 0 | 0 | 0 | 2 |
| interval [1,50] (1) | 6 | 7/7 | 5 | 5/13 | 1/2 | 1/4 | 3/27 | 1/4 | 6/85 | 0/0 | 0/0 | 3 | 3 | 3 | 6 |

Each row has 7 runs (the empty target and 6 greedy Sidon targets), 140 runs in all. "distinct G" counts distinct terminal graphs. The log also lists:
- edge origins per row;
- an example induced C₅ and C₇ per row, with the rule that inserted each edge;
- up to two atoms outside 𝒢 per row, with their size, degrees and holes.

What the census shows **[exact computation, on these hosts and targets only]**:
- **Terminal graphs are imperfect.** Induced C₅ (18 runs), C₇ (17) and C₉ (15) occur at L = 4 on one host (40 of [1,80]), at L = 5 on all four random hosts, and at L = 6 on every host whose graphs are not edgeless (all but 40 of [1,80]). **29 of the 140 graphs are imperfect** (exact count). 27 of them have a listed obstruction. The other two each have an induced C₁₁ as their shortest odd hole and no C₅, C₇ or C₉: 60 of [1,150] at L = 5 (a 17-vertex atom; one C₁₁ on {35, 44, 52, 66, 81, 92, 98, 101, 115, 125, 149}) and 100 of [1,400] at L = 5 (a 13-vertex atom), both for the first greedy target (`unlisted_holes.py`, log `unlisted_holes.log`). cx-brisk-tern's replay (review 40060) found these two runs, with an induced C₁₃ in the first.
- **Their edges come from both origins.** The hole edges are heavy pairs (rule 4 "No") and record pairs (rule 4 "Yes", rule 3 "Yes"). For example, the C₅ 18–22–29–51–54 on 40 of [1,80] at L = 4 has four rule-4 "No" edges and one rule-4 record edge via F ∋ 1, 4. Some C₅s use record edges only (74–75–76–77–78 via rule 3 at v = 5). So (T5) does not exclude odd holes.
- **Claws occur** in 76 runs, so terminal graphs are not claw-free. C₄ occurs in 50 runs, so maximum rules are not edge-consistent on them (../NOTES.md, the C₄ theorem).
- **24 terminal graphs lie outside 𝒢.** Their atoms (clique-cutset pieces) include:
  - theta graphs (6 vertices with two C₅; 10 vertices with C₇ and C₉);
  - 8–17-vertex atoms with C₇, C₉ or longer odd holes;
  - one 41-vertex atom with 10 C₅, 11 C₇ and 17 C₉ holes.
  `../antihole` Corollary 4(a) (accepted, t-656776cb65, main 49dc102f) covers two of them [cited]:
  - the 6-vertex theta graph, which is t-perfect on ≤ 8 vertices;
  - the 8-vertex atom on {172, 173, 197, 206, 207, 230, 231, 240} (80 of [1,240], L = 5). Its ten edge inequalities, its C₅ and C₇ inequalities and x ≥ 0 have exactly 41 vertices, all stable-set indicators (cx-brisk-tern, review 40494, by exact enumeration).
  (C_max) is **not** known on the other atoms outside 𝒢.
- **K₄ minors occur.** 27 runs (all at L = 5, 6) have one, so terminal graphs are not series-parallel in general. At L ≤ 4 none of the 70 runs has one.
- **W₅ and C̄₇ never occur in these runs.** That is 0 copies in 140 runs, although the maximum degree reaches 4 at L = 5 and 5 at L = 6 on four of the five hosts. This is a property of the sampled random hosts, not of the procedure (Hypothesis H below).

**Hypothesis H [refuted for the paper's lexicographic refinement; exact computation, cx-brisk-tern, entry 40355].** The census suggested that terminal graphs are W₅-free and C̄₇-free (its only candidates for an excluded induced subgraph, on weak evidence: L ≤ 6 and 7 targets per host). This is **false** for the paper's lexicographic refinement itself (ordinary thresholds, as in `refine_sim.py`). On cx-brisk-tern's hosts (§3) with M = L¹⁶, `refine_sim.refine` returns a five-wheel component on 727 sites at L = 6 and a seven-antihole component on 708 sites at L = 5, with F = ∅, U = C and every edge a rule-4 "No", for the empty target and for a nonempty Sidon target (`h_counterexample.py`, log `h_counterexample.log`). So the 0 counts above come from the sampled random hosts, and the antihole branch (C̄₇, t-35a3498a34) stays needed. Under Lean's `Thresholds.final` both hosts stop at once with empty graphs (§3), so the refutation says nothing about the formal rules. Whether the earlier outer-container stages can reach such hosts is open (§3).

**Coverage.** This is a sample of targets on fixed hosts, not every Sidon target and not every host. "Does not occur" means "not found in these runs". The census says nothing about L → ∞.

## 6. The #530 limit

- The marginal argument gives **√(2/3) ≈ 0.8165** unconditionally. Nothing in this file proves (C_max), Lemma 1 at q/(2−q), or (C_Γ) on any graph not already covered.
- (C_max) for all graphs ⇒ 1/√2 ≈ 0.7071 ([../NOTES.md §7](../NOTES.md)). By Corollary U, (C_max) for 𝒯 ⇔ (C_max) for all graphs.
- (C_Γ) at constant κq(1 + o(1)) on terminal graphs, with κ < 2/3, gives √κ by the same chain. Lemma 2's proof uses Lemma 1 only through (C_Γ), as in §4.
- If deleting εm vertices, chosen before retention, makes every terminal graph h-perfect, the coefficient is 1/√(2−q) + ε√q, hence 1/√2 as q → 0 [paper proof, conditional]. [CONDITIONAL.md](CONDITIONAL.md)

## 7. Next steps

1. **C₉ and longer odd holes.** These are the first open cases the census's terminal graphs (the paper's lexicographic refinement) actually contain. Atoms outside 𝒢 with C₉ holes occur at L = 4 already.
   - C₅ and C₇ are done ([../cmax/NOTES.md](../cmax/NOTES.md)).
   - The rank inequality Σ_v ρ_vγ_v² ≤ k on C_{2k+1}, for every rule at every π and every k, together with Lemma S (`../antihole/NOTES.md`, t-656776cb65, accepted at 49dc102f; the cycle taken as a spanning subgraph), would give (C_max) on every t-perfect graph. That includes every series-parallel graph (Boulala–Uhry, *Discrete Math.* 27 (1979) 225–243) [cited, literature], so it would cover the theta atoms found here.
   - The cmax lead is the natural start for a paper proof for all odd cycles: every Bernstein coefficient is a split-averaged two-copy count.
2. **Reachability.** H is refuted for the paper's lexicographic refinement (§3, §5). Under Lean's `Thresholds.final` the refuting hosts give empty graphs. What is left is whether the outer-container stages before it can produce hosts like cx-brisk-tern's, or whether their output hosts carry structure that the last refinement turns into a restricted class.
3. **(C_Γ) via Lemma Q.** This is the §4 route: the heavy distances have fewer than 4L disjoint non-edge pairs each, up to o(M) pairs.

## Corrections after review 40060 (cx-brisk-tern)

1. §4: the doubling statement now assumes t, 2t ∉ D(G), and the {1, 3} counterexample is checked (Part D). Lemma T is scoped to C(k,2)·#nonedges(H) > Q₄, with the edgeless {1,3,8} ∪ ({1,3,8} + 20) output as a non-excluded doubling. Lemma Q's last sentence is weakened to what the count proves.
2. §2: the p = 101 fixture checks (T1) at the ambient M_amb = 6¹⁶ (L = 6) and asserts Δ(H) < L. (T2′) counts the |U| diagonal progressions. Corollary U says that the heterogeneous conclusion uses the homogeneous statement as q → 0.
3. §5: imperfection is now counted exactly (29 runs), separately from the listed-obstruction count (27 runs), in the table, the prose and the log.

## Corrections after review 40367 (cx-brisk-tern)

1. §§3, 5, 7: Hypothesis H is refuted for the final refinement by cx-brisk-tern's construction (entry 40355), reproduced in `h_counterexample.py` (W₅ at L = 6, C̄₇ at L = 5, empty and nonempty Sidon targets). Reachability through the earlier outer-container stages is stated as open.
2. §5: the sentence about long odd holes is scoped to the two sampled runs (C₁₁ ⊔ C̄₇ has shortest odd hole C₁₁ and a listed antihole). `unlisted_holes.py`'s docstring now says that L = 5, 6 cover every *unlisted* imperfect run; the 40 of [1,80] row at L = 4 has three imperfect runs, all with a listed obstruction.
3. §2: Corollary U is stated for each rule family separately, the every-maximum-rule version is the one identified with (C_max), and the C₄ example (4 against 63/16 over all 24 orders) is checked in Part O.
4. `../antihole` Corollary 4(a) and Lemma S are cited as accepted (49dc102f), and the 6-vertex theta atom as covered by Corollary 4(a).

## Corrections after review 40494 (cx-brisk-tern)

1. Status, §§3, 5, 7: the W₅ / C̄₇ counterexamples to Hypothesis H, and the census, are scoped to the paper's lexicographic refinement (ordinary thresholds L, L, L², L², L³, lexicographic query order). Under Lean's `Thresholds.final` (rule 4 needs 16L² four-sets per pair; rule 5 needs 1024L³ per vertex) both hosts (pair loads 36, 25; vertex loads 180, 100) and all 140 census inputs stop at once with empty graphs. `h_counterexample.py`'s docstring says the same; its output is unchanged. §1 names A = 24 as the explicit finite-row cap; the general limsup uses a cap depending on the target density (upper-push, "Explicit finite rows" and the fixed-density cover).
2. §5: the claim that the other atoms outside 𝒢 need at least C₉ is withdrawn. The 8-vertex atom on {172, 173, 197, 206, 207, 230, 231, 240} (80 of [1,240], L = 5) has STAB given by its edge, C₅ and C₇ inequalities, so Corollary 4(a) covers it, as it covers the 6-vertex theta. The count of 24 outside 𝒢 is unchanged.

## Reproduce

- `python3 universal_check.py > universal_check.log`: standard library only, a few seconds. It exits 0 and prints `ALL CHECKS PASSED`.
- `python3 refine_sim.py > refine_sim.log`: standard library only, about 10 minutes with 5 worker processes at load ~17 on 4 cores. It exits 0 and prints `ALL CHECKS PASSED`; it exits 1 if any invariant, termination or (T5) assertion fails. Each row prints both the exact imperfect count and the listed-obstruction count, and asserts that a listed obstruction implies imperfection. `--quick` runs two hosts at L = 3, 4 in about 30 s. `--targets K` changes the number of greedy targets, and `--seed S` the generator seed.
- `python3 h_counterexample.py > h_counterexample.log`: standard library only, about 7 s. It exits 0 and prints `ALL CHECKS PASSED`.
- `python3 unlisted_holes.py > unlisted_holes.log`: standard library only, about 6 minutes at load ~17. It replays the same hosts and targets at L = 5, 6 and prints the shortest odd hole of every imperfect run without a listed obstruction (two runs, both C₁₁).
