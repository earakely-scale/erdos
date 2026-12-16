# (C_max) on line graphs: the odd-set facets of the matching polytope

Task t-9a1d836712. Notation as in [../NOTES.md](../NOTES.md) §0 and [../cmax/NOTES.md](../cmax/NOTES.md) §0, with the vertices of the line graph L(H) being the edges e of H: each edge e is retained with probability π_e, X is the retained edge set, γ_e = P(e ∈ f(X₋ₑ ∪ e)), ρ_e = π_e(2−π_e), c_e = π_e/(2−π_e), so p_e²/c_e = ρ_eγ_e².

**Result.** (C_max) on L(H) is equivalent to one inequality per odd set (§1). For every 2-connected factor-critical H on 5 vertices (all 8 up to isomorphism, by edge count {5:1, 6:1, 7:2, 8:2, 9:1, 10:1}; `gen.log`) and 13 on 7 vertices, no tested maximum-matching rule violates any odd-set inequality. That includes C₇ plus one chord (both types), C₇ plus two chords (all 10 types) and the non-Hamiltonian θ(2,3,3).
- [computation] It was checked at 6 rational π for 1 000 random generic maximum-matching rules per H. The same was done for 1 000 maximum-weight rules (the every-rule version).
- [computation] Every distinct rule among 300 samples per H other than K₅ (5 554 maximum-matching rules in all, plus 1 860 maximum-weight rules on the 7 five-vertex H other than K₅) has an exact Bernstein certificate on [0,1]^E for every odd set with |S| ≥ 5. The separate ten-edge experiment treats K₅. [Petersen complement](../alpha2/petersen.md)
- [proved from ../exact7/NOTES.md] Every odd-set inequality whose H[S] has at most 7 edges holds for every rule on every line graph (§2). The new cases above are therefore the H[S] with 8 or 9 edges.
- **What this is not.** No complete rule enumeration was done, so this is **not** a proof of (C_max) on any new line graph. The general odd-set inequality for maximum-matching rules is **open**. The #530 constant is unchanged.

Labels: **[proved]** means a paper proof in this file; **[cited: file §]**; **[computation]** means exact rational arithmetic on the stated finite sets of rules and π.

## 1. The reduction to odd-set facets

- **Facets** [cited: Edmonds 1965; Pulleyblank–Edmonds 1974]. STAB(L(H)) is the matching polytope of H. Its facets are x ≥ 0, the stars x(δ(v)) ≤ 1, and x(E(S)) ≤ (|S|−1)/2 for the S ⊆ V(H) with H[S] 2-connected and factor-critical. The triangle facets are the case |S| = 3.
  `lg_check.py facets` re-checks, on every tested H, that each such inequality is valid for all matchings and that its tight matchings have affine rank |E|−1 [computation: 83 inequalities].
- **Stars and triangles hold for every rule** [cited: ../greedy/NOTES.md "Corollary for any rule"; ../NOTES.md §5, clique case, with ../cmax/NOTES.md Lemma 1a]. A star and a triangle of H are cliques of L(H).
- **Maximum rules.** A maximum rule on L(H) picks a maximum matching of the retained edges, since independent sets of L(H) are matchings of H.
- **Reduction** [proved from the three points above and ../NOTES.md §0: the clique value is (ρ_eγ_e²)_e ∈ STAB]. (C_max) on L(H) at π holds iff Σ_{e ∈ E(S)} ρ_eγ_e² ≤ (|S|−1)/2 for every maximum-matching rule and every S with H[S] 2-connected and factor-critical.

**Lemma L1 (generic rules suffice, per facet)** [proved]. Fix π ∈ (0,1]^E and one odd set S, with b = (|S|−1)/2. For generic a > 0 let f_a be the rule that takes a maximum-cardinality matching of X and, among those, the one of largest a-weight. If every f_a satisfies Σ_{E(S)} ρ_eγ_e² ≤ b, then so does every maximum rule, randomized included.
*Proof.* Let P*_max be the closed convex hull of the marginal vectors of maximum rules. Its support function is h(a) = E α_a^max(L(H)_π) [cited: ../NOTES.md §5 "Maximum rules only"], and h is continuous because α_a^max is a maximum of finitely many linear functions of a.
Let T = {p ≥ 0 : Σ_{e∈E(S)} p_e²/c_e ≤ b}. T is closed, convex and down-closed in the orthant, so it suffices to compare h and h_T on a ≥ 0. For p ≥ 0 we have a·p ≤ a⁺·p, and h_T(a) = h_T(a⁺).
- If a_e > 0 for some e ∉ E(S), then h_T(a) = +∞.
- Otherwise a vanishes off E(S), and h_T(a) = √(b Σ_{E(S)} a_e²c_e) by Cauchy–Schwarz. Take generic a^ε > 0 with |a^ε − a|_∞ ≤ ε. Then
  h(a^ε) = a^ε·p(f_{a^ε}) ≤ √(Σ_{E(S)} (a^ε_e)²c_e)·√(Σ_{E(S)} p_e²/c_e) + ε|E| ≤ √(b Σ_{E(S)} (a^ε_e)²c_e) + ε|E|.
- Let ε → 0 and use continuity: h(a) ≤ h_T(a). So P*_max ⊆ T. ∎

The scripts sample f_a for maximum-matching rules: key (|M|, a(M)), with a tie returning None and being resampled. They sample the maximum-weight rule (key a(M)) for the every-rule version of ../cmax/NOTES.md Lemma 1d.

**Lemma L2 (every rule: S is local)** [proved from ../cmax/NOTES.md Lemma 1a]. L(H)[E(S)] = L(H[S]). Restriction therefore turns any rule on L(H) into a rule on L(H[S]) with the same γ_e for e ∈ E(S).
So if the full odd-set inequality holds for every rule on L(H[S]), the S-inequality holds for every rule on every L(H) with H ⊇ H[S] induced.
For maximum rules this restriction does not preserve maximality. So the computation checks the inequalities with S ⊊ V(H) separately on each tested H.

**Lemma L3 (corners; no slack for deterministic rules)** [proved]. Take a corner π ∈ {0,1}^E with retained set X, so ρ_e = 1 on X and 0 off it, and γ_e = P(e ∈ f(X)) for e ∈ X. Its value is Σ_{e∈X∩E(S)} γ_e² ≤ Σ γ_e = E|f(X) ∩ E(S)| ≤ ν(H[S]) = b. For a deterministic rule the value is |f(X) ∩ E(S)|, which is the Bernstein corner check of §3.
Take S = V(H) and a deterministic maximum rule (each f_a of Lemma L1 is one). At π ≡ 1 the rule picks a maximum matching f(E) of the factor-critical H, which has b edges, and γ_e is 1 on f(E) and 0 elsewhere, so the value equals b.
So the full odd-set inequality is **tight at π ≡ 1 for every deterministic maximum rule**. This is why the ratios at q = 99/100 in logs/rules.log approach 1. `rules` asserts this tightness for every sampled rule (all are deterministic f_a).
A randomized maximum rule need not be tight there: equality in Σγ_e² ≤ Σγ_e needs every γ_e ∈ {0,1}. For example, choosing uniformly among the five maximum matchings of C₅ gives γ_e = 2/5 on every edge and value 4/5 < 2 at π ≡ 1 (cx-north-wren, 41871).

## 2. What is already known (cited, not redone)

- **Odd holes** L(C_{2k+1}): C₅ and C₇ hold for every rule at every π [cited: ../cmax/NOTES.md Theorem 2], and C₉ also [cited: ../antihole/NOTES.md §7]. For k ≥ 3, the founder's t-581992d587 (accepted as `cbe1cef3`) reduced the odd-cycle rank bound to the then-open case Ω. C₅ (H5:m5) is in the lists below only as a control.
- **Every graph on ≤ 7 vertices** [cited: ../exact7/NOTES.md Theorem, exact computation]: every rule, at every π ∈ [0,1]^V, has the clique value.
  With Lemma L2 this gives [proved from that theorem]: **every odd-set inequality whose H[S] has at most 7 edges holds for every rule, hence every maximum rule, on every line graph L(H).** For |S| = 5 that is H[S] = C₅, C₅ + chord and both 7-edge graphs (H5:m5, m6, m7#1, m7#2 below). For |S| = 7 it is H[S] = C₇.
  So the sampled certificates of §3 go beyond this theorem only where H[S] has 8 or 9 edges. Those are the three 5-vertex H with 8 or 9 edges (H5:m8#1, m8#2, m9#1 = K₅ − e) and the full facet of each of the 13 seven-vertex H, which all have 8 or 9 edges.
- **L(K₅)**, the complement of the Petersen graph, has α = 2. The `rules` command here tests six retention vectors. The ten-dimensional midpoint certificates are recorded separately. [Petersen complement](../alpha2/petersen.md)
- **n ≤ 8 search** [cited: ../search/NOTES.md]. It covers every L(H) with ≤ 8 vertices, i.e. |E(H)| ≤ 8, at 8 homogeneous q with a float branch and bound. Of the graphs here that is all 5-vertex H with ≤ 8 edges, both C₇ + 1 chord and θ(2,3,3).
  **New ground here:** K₅ − e (9 edges) and the ten C₇ + 2 chords (9 edges); heterogeneous π; and whole-box certificates for the sampled rules.

## 3. Computation: [lg_check.py](lg_check.py) [computation]

Standard-library Python only. Integers and Fractions; `if not __debug__` guard. `./run_all.sh` reruns everything (JOBS=4 parallel). On a 4-core host at load about 20 it took 24 min. It writes `logs/*.log`, each ending with its command line and rc, and `logs/summary.txt`. The run exits 1 if any check fails.

| subcommand | what it checks | log |
|---|---|---|
| `gen` | 2-connected factor-critical H on 5 vertices by brute force over all labelled graphs up to isomorphism: one each with 5, 6, 9 and 10 edges, two each with 7 and 8; all Hamiltonian. The 7-vertex list: C₇ + 1 chord (2 types), C₇ + 2 chords (10 types), θ(2,3,3). | gen.log |
| `facets` | every odd-set inequality of every tested H is valid and facet-defining (83 inequalities). | facets.log |
| `rules` | 1 000 random generic maximum-matching rules and 1 000 maximum-weight rules per H (21 graphs). Exact p at 6 rational π: q = 1/10, 1/2, 9/10, 99/100, one random π ∈ (0,1)^E and one random π ∈ [9/10, 1)^E. Checks every odd-set facet (rc 1 and a witness on a violation) and every star as a control. Self-tests: the rule equals the brute-force best matching inside every X (first 3 rules); p equals the definition-level Fraction sum (first rule); Lemma L3 tightness. | rules.log |
| `record` | reproduces the n = 6 search record for L(C₅ + chord) at all 8 q: the exact worst value over the distinct sampled maximum-matching rules and all STAB facets equals results/results_n6.jsonl to < 1e-9 (the record is stored as a float). | record.log |
| `bern` | whole-box certificate. For each distinct sampled rule (300 samples per H) it computes the exact Bernstein coefficients of b − Σ_{E(S)} ρ_eγ_e² (degree 2 per variable, [cited: ../cmax/NOTES.md §2 Remark]: a coefficient is the split average of b − \|K∩R∩E(S)\|). It then runs exact de Casteljau bisection until every sub-box has coefficients ≥ 0. Self-test: the Bernstein form at a random rational point equals the direct exact value. | bern_max_*.log, bern_wt_*.log |
| `bern --neg` | negative control: with b − 1/10 in place of b the check finds a negative corner coefficient (a genuine violation of the weakened bound) on L(C₅ + chord). | bern_neg.log |

**Outcome** (all rc 0):
- `rules`: no violation. The overall maximum of value/b over all facets is < 1. It approaches 1 only at π near 1, where Lemma L3 makes the full facet tight. At q = 1/2 the printed full-facet ratio is at most 0.924774 for maximum-matching rules (H5:m7#1) and 0.940620 for maximum-weight rules (H5:m10#1 = K₅; 0.939812 without K₅), over all 21 H (rules.log). Every exact value is < b; the float "max ratio 1.000000000" lines are exact values such as 1 − 10⁻¹² at q = 99/100.
- `bern`, maximum-matching rules: every distinct sampled rule (59 to 300 per H) is certified on the whole box for every odd set with |S| ≥ 5. That is 20 graphs (the 7 five-vertex H other than K₅ and the 13 seven-vertex H; 20 `bern_max_*` logs) and 37 (H, S) pairs.
- `bern --weight` (maximum-weight rules, the every-rule version, full odd set) on the 7 five-vertex H other than K₅, C₅ included (7 `bern_wt_*` logs): every distinct sampled rule is certified on the whole box. By Lemma L2 this bears on every 5-vertex odd set of every line graph.
- **Bisection is often needed.** On C₇ + 1 chord (type 1), C₇ + 2 chords types 3, 5 and 8, all 284–299 sampled rules pass the full facet with no bisection. On every other H, some rules need up to about 30 bisections.
  So, unlike C₇ and C̄₇ [cited: ../cmax/NOTES.md §2, ../antihole/NOTES.md §2], the split-averaged two-copy counts E|K∩R∩E(S)| can exceed b for some patterns. A paper proof by split averages alone would have to combine several multi-indices.
  Maximum-matching rules need more bisections than maximum-weight rules on the same H.
- **A bisection detail.** The full facet is tight along whole box edges: when all other edges are retained, the value can be b for every π_e. Splitting the first degree-1 axis of the most negative coefficient then never terminates (67 of 149 rules on C₅ + chord hit the depth cap). The script splits the least-split such axis instead, and every rule then terminates.

## 4. What remains open, and next steps

- **Complete enumeration.** The results above cover sampled rules only. The exact rule enumerator of ../antihole/NOTES.md §2 (enum_fast.py, numpy/scipy) applied to L(H) for the six 5-vertex H other than C₅ and K₅ (6–9 line-graph vertices; by §2 only the three with 8 or 9 edges are new) would list all generic maximum-weight rules. Together with `bern --weight` and Lemma L2, that would prove [computation]: **every 5-vertex odd-set inequality with H[S] ≠ K₅ holds for every rule on every line graph.** Every maximum-matching rule is a maximum-weight rule (add a large constant to a), so this covers (C_max) too. It was not run in this task.
  **H[S] = K₅.** On L(K₅), the full odd-set inequality holds on [0,1]¹⁰ for 256 sampled generic maximum-cardinality matching rules with weight tiebreaks and 256 sampled abstract edge-first rules [computation]. The ten-coordinate midpoint grid certifies both samples. The census counts 3,650,968 generic rule classes up to symmetry. Extending the rank certificate to every maximum-matching rule remains open. [Certificates and exhaustive-cost measurements](../alpha2/petersen.md)
- **A proof for all factor-critical H**, e.g. by the ear decomposition (one ear added to an odd cycle): open. Gallai–Edmonds and Lemma E of t-581992d587 are natural tools. The tightness of Lemma L3 means any proof must be exact at π ≡ 1 for deterministic rules.
- The general (C_max) and κ < 2/3 are untouched.
