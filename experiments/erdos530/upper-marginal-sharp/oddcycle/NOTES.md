# (C_max) on odd cycles: split-averaged two-copy counts — the reduction to case (Ω)

Task t-581992d587. Builds on [../NOTES.md](../NOTES.md) §1 (two-copy sets K, R) and [../cmax/NOTES.md](../cmax/NOTES.md) §§1–2 (support-function reduction, the Bernstein Remark).

**[Proved reduction.]** This note reduces (OC_k) to case (Ω). Its two main results are

- (OC_k) holds, for every k ≥ 2, at every pattern with a zero, for every rule with a dominant vertex, and at every pattern whose 1-set O has no edge (§§1–3).
- For every k ≥ 4, (OC_{k−1}) implies (OC_k) at every pattern outside one case, **(Ω)** (§§4–5).

The exact C₇ base and this reduction give (OC_k) for every k ≥ 3 once (Ω) is proved for k ≥ 4. Theorem P3 handles patterns with no four consecutive one-copy vertices. The complementary case is now proved from exact computation for every run structure. Section 7 records the earlier checks of all 148 C₇ classes and 10 000 random rules each on C₉ and C₁₁. [Theorem P3](OMEGA.md) · [Completion of (Ω)](OMEGA4.md)

Labels:
- **[proved]**: the paper proof is in this file.
- **[cited: file §]**: proved or computed in the file named.
- **[computation]**: [split_check.py](split_check.py), exact integer/Fraction arithmetic over the rules named in §7. Section 7 gives the counts for these tests.

`run_all.sh` reruns every check and writes `logs/*.log`; each log ends with its command line and rc, and the driver exits 1 if any run fails or two digests differ (`./run_all.sh c7_rules.log full11.log` reruns only the named logs). The Python part takes about 36 minutes on 4 cores at load 7–11 (longer at higher load, §7) and the split_full.c part about 12 minutes. It needs python3 (standard library) and a C compiler (`cc -O2 -pthread`). The additional census in [OMEGA4.md](OMEGA4.md) uses C++20.

## 0. Statement

C = C_{2k+1}, V = ℤ/n, n = 2k+1. Weights a ∈ (0,∞)^V are *generic*: every Y ⊆ V has a unique maximum-a-weight independent subset f(Y). Genericity gives a_u ≠ a_v on every edge uv (compare {u} and {v} inside Y = {u,v}).

h(Y) = {v : v ∈ f(Y ∪ {v})}. Whether v ∈ h(Y) does not depend on whether v ∈ Y.

A *pattern* is e ∈ {0,1,2}^V, with D = e⁻¹(2), O = e⁻¹(1), R = D ∪ O. A *split* is S ⊆ O, with A = D ∪ S and B = D ∪ (O∖S). Put K(S) = h(A) ∩ h(B) ∩ R: the two-copy set K∩R of ../NOTES.md §1 with X = A, X′ = B. The split average is μ(e) = 2^{−|O|} Σ_S |K(S)|. Since K(S) = K(O∖S), μ(e) is also the average over the splits with any one fixed u ∈ O in A.

The degree-(2,…,2) Bernstein coefficient of P = k − Σ_v ρ_vγ_v² at e is k − μ(e) [cited: ../cmax/NOTES.md §2, Remark].

**(OC_k).** μ(e) ≤ k for every generic a on C_{2k+1} and every pattern e.

(OC_k) makes every Bernstein coefficient of P nonnegative, so P ≥ 0 on the whole box; with ../cmax/NOTES.md Lemmas 1a–1d and t-perfection of odd cycles this is (C_max) on C_{2k+1}.
- (OC_2) is **false**: 2 of the 12 C₅ rule classes have μ = 17/8, each at exactly two patterns: the all-ones pattern and one pattern with |D| = 1 (D = {4} for entry 9 of rules5.json, D = {2} for entry 11; R = V in both) [cited: ../cmax/NOTES.md §2; reproduced, logs/c5_rules.log]. (C_max) on C₅ is still true there, by bisection.
- (OC_3) holds: all 148 C₇ classes [cited: ../cmax/NOTES.md §2, logs/bern7.log; rechecked, logs/c7_rules.log].
- (OC_4) holds: t-999d5a5e8d (accepted 40856) enumerated C₉ exactly, and none of its 1 903 classes needs bisection.

## 1. The edge lemma [proved]

**Lemma E.** Let G be any graph, f any deterministic rule (f(Y) ⊆ Y independent), uv an edge and e any pattern. Then E_S |K(S) ∩ {u,v}| ≤ 1.

*Proof.*
- K ∩ A ⊆ f(A), because A ∪ {v} = A for v ∈ A. Likewise K ∩ B ⊆ f(B). Both sets are independent.
- So u, v ∈ K forces one of them into A∖B and the other into B∖A. That needs e_u = e_v = 1 and opposite coins.
- Let ι flip the coins of u and v. It is an involution on the splits with opposite coins on u, v.
- Suppose u ∈ A∖B, v ∈ B∖A and u, v ∈ K(S). At ιS the sets are A′ = A − u + v and B′ = B − v + u.
  - u ∈ h(A′) means u ∈ f(A′ + u) = f(A + v). But v ∈ f(A + v), since v ∈ h(A), and uv is an edge. So u ∉ K(ιS).
  - Likewise v ∉ h(B′), since B′ + v = B + u and u ∈ f(B + u).
- So each pair {S, ιS} contributes at most 2 to Σ_S |K ∩ {u,v}|, and every other split contributes at most 1. ∎

**Corollary Z (a zero in the pattern) [proved, every k ≥ 1].** If e_z = 0 for some z, then μ(e) ≤ k.
The path C − z has a perfect matching M of k edges. Since K ⊆ R ⊆ V − z, |K| = Σ_{uv∈M} |K ∩ {u,v}|; apply Lemma E. ∎

So only R = V matters. For R = V, summing |K ∩ {u,v}| over all 2k+1 edges counts each vertex of K twice, which gives the exact identity

  μ(e) = k + ½ − ½ Σ_{uv} s_uv,  where s_uv = P(u,v ∉ K) − P(u,v ∈ K) ≥ 0 (Lemma E).

So (OC) at e ⟺ Σ s_uv ≥ 1. The failing C₅ classes have Σ s = 3/4. Equivalently, for any one vertex t, with M_t the perfect matching of C − t: μ(e) = k + P(t ∈ K) − Σ_{uv∈M_t} s_uv.

## 2. No two adjacent ones [proved]

**Lemma I.** If O has no edge, K(S) is independent for every S, so |K(S)| ≤ k.
*Proof.* An edge inside K needs one end in A∖B ⊆ O and the other in B∖A ⊆ O (proof of Lemma E). ∎

## 3. A dominant vertex [proved, every k ≥ 2]

**Lemma D.** If a_y > a_{y−1} + a_{y+1} for some y, then μ(e) ≤ k for every e.
*Proof.* Let x = y−1 and z = y+1.
- If y ∈ Y and y ∉ f(Y), then f(Y) − {x,z} + y is independent and heavier, a contradiction. So y ∈ f(Y) whenever y ∈ Y. Hence y ∈ h(Y) for every Y, and x, z ∉ h(Y) whenever y ∈ Y.
- If e_y = 0, Corollary Z applies.
- Otherwise y ∈ A ∪ B, so x, z ∉ K and y ∈ K always. So |K| = 1 + |K ∩ Q| with Q = V − {x,y,z}, a path on 2k − 2 vertices. Q has a perfect matching, so Lemma E gives E|K ∩ Q| ≤ k − 1. ∎

## 4. Folding at a local maximum [proved]

Let y be a strict local maximum (a_y > a_x, a_z, where x = y−1 and z = y+1) that is not dominant (a_y < a_x + a_z; equality is excluded by genericity). One exists unless some vertex is dominant: the heaviest vertex is a strict local maximum.

G′ = C_{2k−1} is C with x, y, z replaced by one vertex w adjacent to x−1 and z+1. Its weights are a′_w = a_x + a_z − a_y ∈ (0, min(a_x, a_z)) and a′ = a elsewhere. For Y ∋ y put Y′ = (Y ∖ {x,y,z}) ∪ ({w} if x, z ∈ Y).

**Lemma F1 (the standard MWIS fold of a degree-2 vertex).** Let Y ∋ y.
- If x ∈ Y and z ∈ Y: f(Y) contains y or contains {x, z}. The map (y ↦ nothing, {x,z} ↦ w) is a bijection between the independent sets of G[Y] of these two kinds and the independent sets of G′[Y′], and it lowers every weight by exactly a_y. So f(Y) ∖ {x,y,z} = f′(Y′) ∖ {w}, and y ∈ f(Y) ⟺ w ∉ f′(Y′) ⟺ x ∉ f(Y) ⟺ z ∉ f(Y).
- Otherwise y ∈ f(Y), and f(Y) = {y} ∪ f(Y ∖ {x,y,z}) = {y} ∪ f′(Y′).
- a′ is generic, because a tie in G′[Y′] lifts to a tie in G[Y].
*Proof.* If y ∉ S = f(Y) and not both x, z ∈ S, then S + y, S − x + y or S − z + y is independent and heavier, since a_y > a_x, a_z. G′ − w = G − {x,y,z} is the same path. ∎

**Lemma F2.** Let y ∈ Y and W_Y = [w ∈ h′(Y ∖ {x,y,z})]. Then:
- v ∈ h(Y) ⟺ v ∈ h′(Y′) for v ∉ {x,y,z};
- x ∈ h(Y) ⟺ z ∈ Y ∧ W_Y, and z ∈ h(Y) ⟺ x ∈ Y ∧ W_Y;
- y ∈ h(Y) ⟺ ¬(x, z ∈ Y ∧ W_Y).
*Proof.* Apply F1 to Y + v, using (Y + v)′ = Y′ + v for v ∉ {x,y,z}, and (Y + x)′ = (Y ∖ {x,y,z}) + w when z ∈ Y. ∎

**Proposition F.** Suppose e_y = 2. Then at every split |K| ≤ 1 + |K′| and K ∖ {x,y,z} = K′ ∖ {w}, where K′ = h′(A′) ∩ h′(B′) ∩ (A′ ∪ B′). The pair (A′, B′) is a uniform split of one pattern e′ of G′, or a ½–½ mixture of two:
- e′_w = 2 if x, z ∈ D;
- e′_w = 1 with z's coin if x ∈ D, z ∈ O (and symmetrically);
- e′_w = 0 if x or z ∉ R;
- if x, z ∈ O: e′_w = 0 when their coins differ, and e′_w = 1 with their common coin when they agree.
So μ(e) ≤ 1 + max μ′ ≤ 1 + (k−1) = k under (OC_{k−1}).
*Proof of |K ∩ {x,y,z}| ≤ 1 + [w ∈ K′].* By F2 (y ∈ A ∩ B):
- x ∈ K ⟺ x ∈ R ∧ z ∈ A ∩ B ∧ W_A ∧ W_B, and symmetrically for z.
- If x ∈ K then y ∉ K: y ∈ h(A) would need ¬(x ∈ A ∧ W_A), so x ∉ A, and likewise x ∉ B, contradicting x ∈ R. The same holds for z.
- x, z ∈ K together give x, z ∈ D and W_A, W_B, so w ∈ A′ ∩ B′ and w ∈ K′. ∎

## 5. The reduction [proved from §§1–4]

**Theorem.** Let k ≥ 4 and assume (OC_{k−1}). Then μ(e) ≤ k for every generic a on C_{2k+1} and every pattern e, except possibly when

  **(Ω)** R = V; no vertex is dominant; no strict local maximum is in D (so every strict local maximum y has e_y = 1); and O contains an edge.

*Proof.* A zero: Corollary Z. A dominant vertex: Lemma D. A strict local maximum in D: Proposition F with (OC_{k−1}). O without an edge: Lemma I. ∎

**Corollary.** If μ(e) ≤ k holds on case (Ω) for every k ≥ 4 (for k = 4 it follows from the exact C₉ check, t-999d5a5e8d, accepted 40856), then (OC_k) holds for every k ≥ 3, by induction from (OC_3).

**Where k ≥ 3 is used.** Only in the base of the induction. The fold lowers k by one, and (OC_2) is false, so the induction must start at the exact C₇ result and cannot be pushed down to C₅. The C₅ failures are at the all-ones pattern, which is in case (Ω) whenever the rule has no dominant vertex, and at the |D| = 1 pattern above. [computation, scratch] Every sampled weight vector realizing entry 9 (4 097 draws) or entry 11 (1 596 draws) of rules5.json has no dominant vertex and no local maximum in D, so both failing patterns are in case (Ω) for all of them.

## 6. Identities for the residual case (Ω)

[OMEGA.md](OMEGA.md) (t-c87780d955) proves μ(e) ≤ k at every pattern with R = V whose O contains no four consecutive vertices, for every k ≥ 2, from a flip lemma and a parity edge count. The identities below concern the remaining patterns. The full bound on them follows from a separate local argument and exact computation. [Proof](OMEGA4.md)

Fix a strict local maximum y, so y ∈ O. Lemma F2 describes h(A) when y ∈ A, but then y ∉ B: B lives on the path C − y, whose ends are x and z, and h(B) does not fold.

**Two exact identities [proved].** Write Δ_v(Y) = [v ∈ h(Y + y)] − [v ∈ h(Y − y)].
- (one-copy lift) Condition on y ∈ A (μ is unchanged, §0). (A, B) ↦ (A, B + y) is a bijection onto the splits of e₂ = e with e_y raised to 2, and K(A, B) and K(A, B + y) differ only where Δ_v(B) ≠ 0. So
  μ(e) = μ(e₂) − E[Σ_{v≠y} [v ∈ h(A)] Δ_v(B) | y ∈ A], and μ(e₂) ≤ k by Proposition F.
  So (Ω) at e needs the expected net loss of h(A)-vertices from h(B) when y is added to B to be at most k − μ(e₂).
- (both copies) 2μ(e) = μ(e₀) + μ(e₂) + β_y − Σ_{v≠y} E[Δ_v(A₀)Δ_v(B₀)], where e₀ has e_y = 0, (A₀, B₀) is a split of e restricted to V − y, and β_y = P(y ∈ h(A₀) ∩ h(B₀)).

**Where Δ can be nonzero [proved].** Let y ∉ Y.
- For a neighbour u ∈ {x, z} of y, Δ_u(Y) ≤ 0: if u ∈ h(Y + y), then y ∉ f(Y + y + u); removing a vertex outside f(Z) from Z does not change f(Z), so u ∈ f(Y + u).
- Δ_v(Y) ≠ 0 only if the run (maximal arc) of Y + v through v contains x or z: otherwise adding y does not touch that component, and f is computed component by component.

**Parity of Δ [proved; cited: cx-brisk-tern, swarm entry 41053, rechecked here].** Along such a run, a nonzero Δ_v has sign + at even distance from y and − at odd distance. Proof: put U = Y + v, I = f(U), J = f(U + y), and suppose I ≠ J, so y ∈ J. On a component of the graph induced by I △ J that avoids y, swapping the two selections gives an independent competitor in U and one in U + y. By uniqueness each selection would have to be strictly heavier than the other there, which is impossible. So I △ J is connected. It is 2-coloured by I and J, so it is a proper arc of the odd cycle. Starting from y ∈ J, membership alternates along the arc, which gives the sign. Consequently a negative product Δ_v(A₀)Δ_v(B₀) needs A₀ + v and B₀ + v to reach v from y around opposite sides of the cycle; the two distances then have different parities because n is odd. The proof in OMEGA4.md bounds the count directly and does not require summing these signs.

**Things tried that fail [computation, floats, drafts only].**
- Pairing each excess split (|K| > k) with a deficit split by flipping one conflict edge: 30 of 8 722 C₇ excess splits have no such flip.
- μ(e) ≤ μ(e₂) at a local maximum y with e_y = 1: false, so the lift above needs the slack k − μ(e₂).
- A consecutive triple T with E|K ∩ T| ≤ 1: fails in 11 of 12 800 C₇ cases.
- Comparing the e_y = 1 pattern directly with the fold of the lifted split: μ(e) ≤ 1 + E[|K′| | y ∈ A] with K′ computed from (A, B + y)′ fails in about 8% of (Ω) cases on C₇ (and pointwise in about 75%).
- Covering P(y ∈ K) by the two end pairs of M_y alone, s_{z,z+1} + s_{x−1,x}: fails in about 17% (C₇) and 20% (C₉) of (Ω) cases.

## 7. Computations [computation]

[split_check.py](split_check.py) uses integer weights and exact integer/Fraction arithmetic. A weight vector is accepted as generic when every comparison of the arc dynamic program is strict, which makes every f(Y) unique. For each rule it computes μ(e) exactly and checks μ ≤ k, and Lemma I, at every pattern (C₁₁ with `--patterns rv`: every pattern with R = V; patterns with a zero are Corollary Z). On every 10th random rule (every rule for C₅, C₇) it also checks Lemma E at every edge and pattern visited, and Proposition F at every split of every pattern with e_y = 2 (a random 1/16 of those patterns on C₁₁ unless `--fold-all` is given). On every rule with weights (random, or a class with `--weights`) it checks Lemma D and Lemma F2 at every Y. It reports the largest μ on case (Ω). split_full.c below removes all sampling.

| log | rules | patterns | max μ | rules with μ > k | (Ω) patterns (rules) | max μ on (Ω); rules attaining k there | lemma failures | time |
|---|---|---|---|---|---|---|---|---|
| c5_rules.log | 12 C₅ classes, with weights | all | 17/8 | **2 (expected 2)**, entries 9 and 11 (0-based) of rules5.json, each at the all-ones pattern and one \|D\| = 1 pattern | 66 (6) | 17/8 | 0 | <1 s |
| c7_rules.log | 148 C₇ classes, with weights | all | 3 | 0 | 3 232 (93) | 3 | 0 | 12 s |
| c7_random.log | 3 000 random C₇ | all | 3 | 0 | 34 148 (1 285) | 3; 538 | 0 | 62 s |
| c9_random.log | 10 000 random C₉ | all | 4 | 0 | 289 840 (4 050) | 4; 184 | 0 | 995 s |
| c11_random_rv.log | 10 000 random C₁₁ | R = V | 5 | 0 | 721 808 (3 798) | 5; 86 | 0 | 1 352 s |
| c11_random_all.log | 300 random C₁₁ | all | 5 | 0 | 19 676 (113) | 5; 2 | 0 | 432 s |

The class files have no weights. [class_weights.py](class_weights.py) proposes integer weights for every class (an LP in scipy, scaled by 10 and rounded; committed as rules5_weights.json and rules7_weights.json, largest weight 90). `split_check.py --rules … --weights …` asserts that each vector rebuilds its stored rule exactly with the integer arc DP, and only then runs Lemma D, F2, Proposition F (every pattern with e_y = 2) and the (Ω) count on it, so scipy is never trusted. No random draw was non-generic. Times are wall times on 4 workers. The final reruns ran at load 7–25 on a shared host (c11_random_rv at about 20–25; it took 678 s at load 7–11); at load 7–11 the Python part of run_all.sh took about 36 minutes. The bound k is attained on (Ω) for every n checked, so no slack is visible there.

**Full coverage [computation].** [split_full.c](split_full.c) (C, libc and pthreads, integer arithmetic only) reads the exact weight vectors of a `split_check.py --random M --seed S` run from `--dump-weights`. On every rule it checks μ ≤ k, Lemma I and Lemma E at every pattern and every split, Lemma D and F2 at every Y, and Proposition F at every split of every pattern with e_y = 2. Nothing is sampled. Both programs print an FNV-1a 64 digest of the per-rule lines "idx max μ #patterns #(Ω) max μ on (Ω)", and run_all.sh fails unless the digests of the matching runs agree (C₇: 3 000 rules, C₁₁: 300 rules). On C₉ the committed c9_random.log has no digest: its rerun with `--digest` did not fit in one turn at load 25. Its (Ω) counts and maxima (289 840 patterns in 4 050 rules, max 4, 184 rules attaining k) equal those of full9.log. Three corruptions of split_full.c were caught while writing it (not committed): a halved fold weight (12 failing rules), one wrong h entry (20), and a forced Lemma I failure (30).

| log | rules | patterns visited | max μ | (Ω) patterns (rules) | max μ on (Ω); rules attaining k | lemma failures | digest |
|---|---|---|---|---|---|---|---|
| full7.log | the 3 000 C₇ vectors of c7_random | 6 561 000 | 3 | 34 148 (1 285) | 3; 538 | 0 | a8165aa27f0ef8e1 = c7_random |
| full9.log | the 10 000 C₉ vectors of c9_random | 196 830 000 | 4 | 289 840 (4 050) | 4; 184 | 0 | ae34caecf1db8214 |
| full11.log | the 10 000 C₁₁ vectors of c11_random_rv | 1 771 470 000 | 5 | 721 808 (3 798) | 5; 86 | 0 | fd23c0af5f0fafcf |
| full11_300.log | the 300 C₁₁ vectors of c11_random_all | 53 144 100 | 5 | 19 676 (113) | 5; 2 | 0 | 6d38f96724f7674e = c11_random_all |

The pure-Python run with the same coverage is `python3 split_check.py 11 --random 10000 --seed 11 --lemma-every 1 --fold-all` (and the same for n = 9). One C₁₁ rule takes about 11 CPU-seconds that way, so the C₁₁ run is about 30 CPU-hours. It is not part of run_all.sh.

Weights are drawn in thirds from uniform [1, 10⁶], from 10⁶·e^{N(0, 1.5²)} (rounded, at least 1), and from the balanced range [10⁶, 2·10⁶], which has no dominant vertex and so the most (Ω) patterns.
Negative controls run while writing the script, not committed: with a′_w replaced by a_x + a_z − ⌊a_y/2⌋, Lemma F2 and Proposition F failures are reported (18 of 30 C₇ rules); with h(V) replaced by V, Lemma E failures and μ > k are reported.
