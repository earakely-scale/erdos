# The second reduction as two monotone sweeps; a gadget in the top common row

Task t-1c9c31b77b (part of t-b90d515265), following [REACH.md](REACH.md). Outcome of part 2: **(c) a conditional
survival theorem and a determinate local reduction, with the missing step named** (§7–§8). Checker:
[sweep_check.py](sweep_check.py), log [sweep_check.log](sweep_check.log) (`python3 -IB sweep_check.py`).

**Notation.** `refine(C, I, L, table)` is [reach_fastrefine.py](reach_fastrefine.py) (cited as rf *n*), the
census refiner [terminal-census/fastrefine.py](../../terminal-census/fastrefine.py) (fr) with a threshold table.
The cutoffs (T1, T2, T3, T4, T5) are (L, L, L², L², L³) for the ordinary table and (L, 2L, 8L², 16L², 1024L³) for
Thresholds.final (rf 22-29); T1 = L in both. I is the Sidon target. At step t: live set U_t, recorded list F_t,
edge set E_t on U_t, stored triples Θ_t, active four-sets A_t (additive four-sets of C, rf 11-19, still marked
alive). The load ℓ_t(P) of a pair P (ℓ_t(v) of a vertex v) is the number of members of A_t containing it
(`pair_q`, `vert_q`, rf 51-52). Pairs are sorted 2-tuples, ordered lexicographically. One step is one pass of the
loop rf 129-177: the first nonempty one of el1, el2, el3, el4, el5 is queried at its minimum.

## 1. Monotone activity [paper proof]

A four-set stops being active when one of its vertices is removed, an edge inside it is added, or a triple inside
it is stored (fr docstring). In the code the only writer of `alive` is `kill` (rf 63-74), which only sets it to
False; `remove` (rf 109-110), `add_edge` (rf 126-127) and `add_triple` (rf 95-98) call it. Hence
A_{t+1} ⊆ A_t and every load is nonincreasing in t. The sets el4 and el5 are initialised as
{P : ℓ_0(P) ≥ T4} and {v : ℓ_0(v) ≥ T5} (rf 53-54), are pruned exactly when a load drops below the cutoff
(rf 71, 74) and are never enlarged, so at every step el4_t = {P : ℓ_t(P) ≥ T4} and el5_t = {v : ℓ_t(v) ≥ T5}.
Both only shrink.

## 2. Sweep lemma, both tables [paper proof]

Put s4 = sorted(el4_0) and s5 = sorted(el5_0) (rf 57). The statements hold verbatim for both tables, with
(T1, …, T5) as above: ordinary T4 = L², T5 = L³; final T4 = 16L², T5 = 1024L³.

**(i) A queried pair leaves el4 at its own step.** Let rule 4 query P = (a, b) (rf 157-159). Since
ℓ(P) ≥ T4 ≥ 1 there is an active four-set through P, so a, b ∈ U and ab ∉ E. If P ⊄ I (No, rf 165), `add_edge`
really adds ab and kills every active four-set containing a and b (rf 126-127), so ℓ(P) = 0. If P ⊆ I (Yes,
rf 160-163), both endpoints are recorded and `remove` kills every four-set through them (rf 109-110). Likewise a
vertex queried by rule 5 is recorded or removed (rf 170-175), so its load drops to 0.

**(ii) Two monotone passes.** Rule 4 queries min el4_t. By (i) and §1 the next rule-4 query is the minimum of a
subset of el4_t \ {P}, all of whose members exceed P. So the rule-4 queries form a strictly increasing
subsequence of s4, each pair at most once, and rule 5 queries a strictly increasing subsequence of s5. This is the
pointer of rf 55-58 and 158, 168. *Which pairs are queried:* the pair P ∈ s4 is queried iff ℓ_t(P) ≥ T4 at the
first step t at which rule 4 acts and every s4-entry below P has left el4; the vertex v ∈ s5 is queried iff
ℓ_t(v) ≥ T5 at the corresponding step of rule 5.

**(iii) Sweep invariant.** If rule 4 queries P at step t, then ℓ_{t'}(P') < T4 for every pair P' < P and every
t' ≥ t (P' ∉ el4_t because P = min el4_t, and §1). If rule 5 queries v at step t, then el4_{t'} = ∅ and
ℓ_{t'}(x) < T5 for every x < v, for all t' ≥ t.

**(iv) Phase split.** Triples are stored only by a rule-5 Yes (rf 173). So before the first rule-5 step Θ = ∅
and el2 = el3 = ∅ (rf 89-94 are their only enlargements). A rule-5 step needs el4 = ∅ (rf 157, 167), which is
permanent by §1. Hence **every rule-4 step precedes every rule-5 step**: phase A uses only rules 1 and 4, and
phase B only rules 1, 2, 3, 5.

**(v) Which four-sets through P (through v) are still active when the sweep reaches it.** A four-set Q ⊆ C is
active at step t iff (a) Q ⊆ U_t, (b) no pair of Q is in E_t, and (c) no triple of Q is in Θ_t (§8 proves
this "state compression"). In phase A condition (c) is empty. The edges present when rule 4 reaches
P = (a, b) are: the No-queried pairs P' < P with both ends live, the complements {x, y} of four-sets
{x, y} ∪ P' active at an earlier Yes step on P' ⊆ I, P' < P, with both ends live (rf 161-163), and nothing else
(rules 2, 3 do not act in phase A). Moreover, if Q ⊇ P is active when rule 4 reaches P, then every pair P' ⊂ Q
with P' < P had ℓ(P') < T4 at that time and ever after (iii), with Q counted in ℓ(P'). For P = (a, b) these are
the pairs of Q through a vertex x < a and the pairs (a, z) with z < b. Vertex version (rule 5 reaching v):
Q ∋ v is active iff it is live, edge-free and triple-free; then every pair of Q has load < T4 and every vertex
x < v of Q had load < T5 when rule 5 passed x.

## 3. Local consequences [paper proof]

(i) Every edge and every stored triple has a vertex outside I. A `2no`/`4no` edge is a queried pair ⊄ I. A
`3yes`/`4yes` edge or a stored triple is a sub-pair (sub-triple) of an additive four-set completed by one or two
vertices of I; if it lay inside I, that four-set would be an additive four-set inside the Sidon set I.

(ii) **Vertices of I are never deleted without being recorded.** Rules 1, 3, 5 No delete their own query, which
is outside I. Rule 1 Yes deletes the neighbours of an I-vertex, and rule 2 Yes deletes the thirds of the triples
through a pair of I; by (i) these are outside I. Hence I ⊆ F_1 ∪ U_1 (also asserted at rf 180), and in
particular **the four marks always reach C2 = F1 ∪ U1**. Only the nine core sites are at stake.

(iii) After a rule-4 No on (a, b), at most one rule-1 step follows, and it acts on a or b. Before the step
el1 = el2 = el3 = ∅ (rule 4 acted), and the step raises only deg a and deg b, by one. If deg a = L, rule 1 acts
on a: it deletes a (a ∉ I) or records a and deletes N(a) ∋ b. Otherwise, if deg b = L, it acts on b in the same
way. Deletions only lower degrees, so el1 is empty afterwards.

(iv) In phase A a vertex outside I is deleted only by rule 1: when its own degree reaches L, or as a neighbour of
an I-vertex whose degree reaches L.

## 4. Placement: the top common row [exact computation on the instances; paper input from REACH]

REACH's translate lemma ("Translates of an arbitrary fixed gadget") puts the gadget into *a* common surviving row
and REACH's marking lemma keeps the first-stage transcript when the marks join I. The sweep (§2(ii)) processes
pairs by their *first* coordinate, so the most favourable placement is the topmost row (M − q, M]: by §2(iii) it
is the last region the rule-4 pointer reaches. Whether the topmost row is common in REACH's M = 5^16
construction is not proved here; REACH's argument gives a common row in the chosen class, not its position
[open]. In the three scaled instances (q = 25, Singer index sets of size h = p + 1, p = 2, 3, 5, M = 25(p² + p + 1)
= 175, 325, 775, J = {25j + 7}, first sample J) the checker asserts that the top row j = N − 1 is common and that
planting the marks leaves the first transcript unchanged [exact computation].

## 5. Top-row confinement [paper proof]

Let W = C1 ∩ [s, M], s = M − q + 1, be the top row, and let τ be the first step that is a rule-4 query with
first coordinate ≥ s, or else the first rule-5 step, or else the end. Every rule-4 query at or after τ lies inside
W (lexicographic order), and by §2(iii) every pair (x, w) with x < s has load < T4 from τ on. So after τ phase A
is a process on at most C(q, 2) pairs of W. The fate of a core site c ∈ W splits into (pre) the edges and
deletions it suffers before τ, all from rule-4 queries with first coordinate < s, and (post) the process from τ.

## 6. Load bounds [paper proof]

**Pair and vertex bounds.** Every active four-set is an additive four-set inside U_t, so loads are at most the
additive counts of U_t: ℓ_t(v) ≤ C(|U_t| − 1, 2) (v and two further sites b, c determine the fourth site up to
the 3 pairings, and each four-set through v arises from 3 choices of {b, c}). In phase B every pair load is
< T4 by §2(iii)-(iv), and each four-set through v contains 3 pairs (v, x), so ℓ_t(v) ≤ (|U_t| − 1)(T4 − 1)/3.

**Window bound.** Let B = U_τ ∩ [1, s) (n_b = |B|), w = q and (a, b) ⊆ W, d = b − a. An additive four-set
{a, b, x, y} through (a, b) is either of sum type (x + y = a + b) or of difference type ({x, y} = {u, u + d}).
Sum type: both x, y ∈ W gives at most ⌊(w − 1)/2⌋ pairs other than (a, b); one end in B needs that end
≥ a + b − M ≥ s − w + 2; both in B is impossible (x + y < 2s ≤ a + b). Difference type: inside W at most
w − d − 1 pairs other than (a, b); u ∈ B with u + d ∈ W needs u ∈ [s − d, s); both in B gives
D^B(d) = #{u ∈ B : u + d ∈ B}. Hence for every t ≥ τ

  ℓ_t(a, b) ≤ ⌊(w−1)/2⌋ + (w − d − 1) + |B ∩ [s−w+2, s)| + |B ∩ [s−d, s)| + D^B(d)
            ≤ 59 + D^B(d) ≤ 59 + n_b     (w = 25).

**Corollary (H0).** If 59 + max_d D^B(d) < T4 at τ, the sweep never queries a pair inside W: τ is the end of
phase A. At L1 = 25 this needs max_d D^B(d) ≤ 565 (ordinary, T4 = 625) or ≤ 9,940 (final, T4 = 10,000).

## 7. Conditional survival theorem [paper proof]

**Theorem.** Suppose (H0) no rule-4 query lies inside W (e.g. by the Corollary of §6), (H1) no core site is
deleted before τ, and (H2) every vertex load is < T5 at τ (e.g. C(|U_τ| − 1, 2) < T5). Then all nine core sites
and the four marks reach C2 = F1 ∪ U1; the core sites lie in U1.

*Proof.* By (H0) τ is the end of phase A or the end of the run, so by (H1) every core site is live at the end of
phase A. By (H2) and §1, el5 = ∅ from τ on, so no rule-5 step happens; then Θ = ∅ forever (§2(iv)), el2 = el3 = ∅,
no edge is added after τ, no degree rises and el1 stays empty: the run ends at τ. So the core sites are in U1. The
marks reach C2 by §3(ii). ∎

At M = 5^16 and L1 = 25, (H2) holds if |U_τ| ≤ 178 (ordinary, T5 = 15,625) or |U_τ| ≤ 5,658 (final,
T5 = 16,000,000). REACH's initial loads (≥ 78,124 on every core pair) show that (H0)–(H2) can hold only after the
sweep has thinned the lower rows: they are statements about the live set when the pointer reaches the top row.

## 8. State compression and the local prediction [paper proof]

**Lemma.** At every step, A_t = {additive four-sets Q ⊆ U_t with no pair in E_t and no triple in Θ_t}.

*Proof.* ⊆: an active Q has its vertices live (`remove` kills it, rf 109-110), no edge (`add_edge` kills it,
rf 126-127) and no stored triple (`add_triple` kills it, rf 95-98). ⊇: Q was killed by one of these three events.
Removal: the vertex is no longer live (vertices never return). Edge ab: an edge disappears only with an endpoint
(rf 101-105), so ab ∈ E_t or Q ⊄ U_t. Triple t ⊆ Q: a triple is dropped only when one of its vertices is removed
(rf 107-108) or an edge inside it is added (rf 124-125); in the first case Q ⊄ U_t, in the second that edge lies
in Q and is still present or Q ⊄ U_t. ∎

**Consequence (prediction).** The run after any step τ is a function of (U_τ, E_τ, F_τ, Θ_τ) alone: el1–el5 are
determined by degrees and by loads of A_τ, which the Lemma recomputes, and the rule-4/rule-5 pointers agree with
"minimum of the eligible set" by §1. For the top-row placement, from τ on the run is a refinement of the
n_b + |W_τ| live sites. The checker's `local_refine` is a from-scratch refiner (no history; recomputes A and all
loads every step) started from the snapshot at τ; its U1, F1, E1, hence the fate of every core site, is the
**predicted fate**.

## 9. Part 3: the final refinement on C2 [open]

Not proved. What is known: by §3(ii) the four marks are in C2. Inside the gadget alone, the mark pair (4, 6) lies
in 5 additive four-sets of gadget sites and (12, 16) in 8 (8 and 11 with the seed residue 7) [exact computation,
counting four-sets in the 13 or 14 residues]. Heaviness in the final refinement on C2 needs ≥ L² = 25 or
16L² = 400 at L = 5, so it must come from C2 outside the gadget (mixed four-sets), and the same mixed four-sets
could make the other core pairs heavy too, unlike the isolated 49928 hosts. Whether C2 supplies enough helper
pairs for the marks and few for the other core pairs is [open].

## 10. Exact computation: the checker

`sweep_check.py` imports reach_fastrefine.py, reach.py (for `check_s1`: the planted nine sites with the two
mark pairs form REACH's S1 component, value 7/2, α = 3), terminal-census/chain.py and sidon.py unchanged. On
every run it asserts: trace output = `refine(...)` output; §2 (both passes strictly increasing, phase split,
rules 2/3 only after rule 5, at most one rule-1 step after a No, acting on an endpoint); §3 (I never deleted
unrecorded, no edge inside I); §5 (confinement after τ); §6 (vertex bound, window bound on every row pair at τ);
§8 (A_τ recomputed from (U_τ, E_τ, Θ_τ) equals the tracer's alive set; `local_refine` from τ ends in the same
U1, F1, E1). It reports (H0)–(H2) and each core site's fate (U1, F1, or deleted by rule r with Yes/No, "-pre"
if before τ). Instances: p = 2, 3, 5 (h = 3, 4, 6; M = 175, 325, 775; 435,203 / 2,821,203 / 7,894,566 four-sets
in C1) × {final, ordinary} × L1 ∈ {2, 3}: 12 runs.

**Results [exact computation, sweep_check.log].** On all 12 runs every assertion passes and **the predicted fate
equals the replayed fate for all nine core sites**; the marks reach C2 on every run.

| table, L1 | T4 | τ | n_b | core in U1 | hypotheses |
|---|---|---|---|---|---|
| final, 2 | 64 | end of run (phase B empty) | 31 | 9/9 | H0, H1, H2 hold; window bound 77, exact row-pair max 60 |
| final, 3 | 144 | end of run (phase B empty) | 99, 98, 102 (M = 175, 325, 775) | 9/9 | H0, H1, H2 hold; window bound 142–145, exact row-pair max 119–121 |
| ordinary, 2 | 4 | rule-4 query inside W | 0 | 2/9 (residues 25, 5) | H0 fails (in-row loads up to 32 > T4) |
| ordinary, 3 | 9 | rule-4 query inside W | 0 | 4/9 (residues 25, 21, 5, 17) | H0 fails |

The final-table outcome is the same on all three instances, and the ordinary-table fates are identical too
(top-zone universality on these sizes). At final L1 = 3 the window bound of §6 reaches T4 (142–145 vs 144), so
the Corollary alone does not give (H0) there; the exact row-pair loads (≤ 121) do. In the ordinary runs every lost core site is lost after τ by rule 1 (its
own degree reaching L1, or as a neighbour of an I-vertex of degree L1): the losses come from the 25-site local
process, whose in-row loads (≤ 32; window bound 35) exceed T4 at L1 ≤ 3. At L1 = 25 the in-row part of the window bound (≤ 59) is far below
both T4 values, so these small-L1 losses do not transfer; the final-table runs are the relevant model.

Runtime: 12 runs on 3 workers, 790 s wall at host load ≈ 10, peak 1.8 GB per worker (the M = 775 runs dominate). A second run gave a byte-identical log.

## 11. What is missing at M = 5^16 [open]

At M = 5^16 a replay is out of reach (≥ 1.57·10^15 four-sets, REACH). By §7–§8 the fate of a top-row gadget is
decided by the live set at τ: survival follows from (H0) max_d D^B(d) ≤ T4 − 60, (H1) no core loss before τ and
(H2) |U_τ| ≤ 178 / 5,658 (or the exact vertex loads < T5); in any case the fate is that of a refinement of
n_b + 25 sites from (U_τ, E_τ). The missing step is a **structure theorem for the live set when the rule-4 pointer
reaches the top row**: its size n_b and repeated differences D^B(d) below the row, and the pre-entry edges at the
core sites. In the scaled final-table runs n_b ≈ 0.5–0.7·T4, which is on the order of T4, so the crude bound
59 + n_b is not decisive there and the exact loads must be used; the companion computation t-92808c1a12 can
measure n_b/T4 and (H1) at larger scale.
