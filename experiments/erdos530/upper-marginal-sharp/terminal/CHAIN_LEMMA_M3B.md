# CHAIN LEMMA at m = 3: the perturbation case is closed (t-0257279938)

Part of PRIORITY t-b90d515265. Follows t-5bc711624e (CHAIN_LEMMA_M3.md), whose definitions, Cases A and B and
step 1 are used unchanged. CHAIN_LEMMA.md (t-ef5c43f6a2) defines HSTAB, chains and shortening by 2.

**Verdict.** Forward at m = 3 (G has a chain s, x₁, x₂, x₃, t of degree-2 vertices, s ≠ t; G' = G with it shortened
to s, y, t; if G' is h-perfect then G is h-perfect): **[paper proof]**, for s ~ t (CHAIN_LEMMA_M3.md) and now also
for s ≁ t (below). With the converse (CHAIN_LEMMA.md, every m ≥ 2), **G is h-perfect ⇔ G' is h-perfect for every
chain with m ≥ 3 interior vertices**. The **forward threshold is m ≥ 3**, and it is sharp: m = 2 fails
(K₄ → odd-K₄ subdivision, CHAIN_LEMMA.md). The chain reduction (`chain_reduce.py`, REACH2_CLOSE) may therefore
shorten every chain with ≥ 3 interior vertices, ending at chains with 1 or 2.

**Lean-checked:** the forward direction for m ≥ 3 (s = t and s ~ t allowed), by a different proof, in `ErdosSwarm/Erdos530ChainForward.lean` (`HPerfect.of_shorten`).

No forward failure at m = 3 among 23,543 exactly checked pairs (11,052 from CHAIN_LEMMA_M3.md, plus 12,491 in
family C2 here) [exact computation], consistent with the proof.

## The perturbation case (s ≁ t) [paper proof]

Hypotheses (CHAIN_LEMMA_M3.md, "Perturbation case"): G' is h-perfect; z is a vertex of HSTAB(G) not covered by
Cases A and B, so with a = z_{x₁}, b = z_{x₂}, c = z_{x₃}:

(★) a, b, c > 0, a + b < 1, b + c < 1, z_s = 1 − a, z_t = 1 − c, and some chain hole C of G is tight:
z(C) = r where |C| = 2r + 1.

Since s ≁ t, C is not the 5-cycle s x₁ x₂ x₃ t, so r ≥ 3. Write z'_y = a + b + c − 1 and z' = z off the chain.

1. **z' ∈ HSTAB(G') = STAB(G').** This is step 1 of CHAIN_LEMMA_M3.md ("The missing step", item 1), checked again
   here: z'_y ≥ 0 because C − {x₁, x₂, x₃} is an s–t path on 2r − 2 vertices covered by r − 1 edge rows, so
   a + b + c = r − z(C − chain) ≥ 1; row sy is z_s + z'_y = b + c ≤ 1 and row yt is a + b ≤ 1 (edge rows x₂x₃,
   x₁x₂ of G); an odd hole of G' through y is C₁' = C₁ − chain + y for a chain hole C₁ of G, and
   z'(C₁') = z(C₁) − 1 ≤ (|C₁'| − 1)/2; every other row of G' is a row of G − chain, which z satisfies. G' is
   h-perfect, so z' = Σ_S λ_S 1_S, a convex combination (Σ λ_S = 1, λ ≥ 0) of stable sets of G'.

2. **The new step: every S with λ_S > 0 meets {s, y, t}.** C' = C − {x₁, x₂, x₃} + y is an odd cycle of G' with
   |C'| = 2r − 1, and z'(C') = z(C) − (a + b + c) + z'_y = r − 1 = (|C'| − 1)/2: the row of C' is tight at z'.
   Each stable S has |S ∩ C'| ≤ r − 1, and Σ λ_S |S ∩ C'| = z'(C') = r − 1 with Σ λ_S = 1, so every S in the
   support has |S ∩ C'| = r − 1. If S missed {s, y, t}, then S ∩ C' would lie in C' − {s, y, t}, a path on
   2r − 4 vertices, so |S ∩ C'| ≤ r − 2. Contradiction.
   (This is exactly the condition "some decomposition of z' has μ_st = z_{x₂}" that CHAIN_LEMMA_M3.md left open;
   here *every* decomposition has it. The tight chain hole, which is what separates the perturbation case from the
   m ≥ 4 argument, is also what closes it.)

3. **Masses.** Split the support into Y = {S ∋ y} (then s, t ∉ S), S_s = {s ∈ S, t ∉ S}, S_t = {t ∈ S, s ∉ S},
   S_st = {s, t ∈ S}; by step 2 these four classes carry all the mass. Their masses λ(·) satisfy
   λ(Y) = z'_y = a + b + c − 1, λ(S_s) + λ(S_st) = z_s = 1 − a, λ(S_t) + λ(S_st) = z_t = 1 − c and the four sum to 1,
   so λ(S_st) = (1 − a) + (1 − c) + (a + b + c − 1) − 1 = **b**, λ(S_s) = 1 − a − b, λ(S_t) = 1 − b − c.

4. **Lift.** Map each S to a stable set of G: S ∈ Y ↦ S − y + {x₁, x₃}; S ∈ S_st ↦ S + x₂; S ∈ S_s ↦ S + x₃;
   S ∈ S_t ↦ S + x₁. Stability: x₁'s neighbours are s, x₂, x₃'s are x₂, t, x₂'s are x₁, x₃ (degree 2 in G), and
   in each case the excluded neighbours are absent (s, t ∉ S for Y; t ∉ S for S_s; s ∉ S for S_t; x₁, x₃ are never
   added together with x₂). Marginals: x₁ gets λ(Y) + λ(S_t) = (a + b + c − 1) + (1 − b − c) = a; x₂ gets
   λ(S_st) = b; x₃ gets λ(Y) + λ(S_s) = c; every other vertex keeps z'_v = z_v. So z ∈ STAB(G).

Together with Cases A and B (CHAIN_LEMMA_M3.md), every vertex of HSTAB(G) lies in STAB(G), so G is h-perfect. ∎

No Hall argument is needed: the four classes have forced masses, and each class has a single valid extension.
Hypotheses used: x₁, x₂, x₃ have degree 2 in G; s ≠ t, s ≁ t; G' h-perfect; (★). The vertex property of z is used
only to reach (★) (CHAIN_LEMMA_M3.md).

**Attempted arguments that did not work (recorded for the reviewer).** (i) The Hall/transportation lift of
CHAIN_LEMMA_M3.md needs μ_st ≤ z_{x₂}, and counting only gives μ_st ≥ z_{x₂}. (ii) An exchange argument, which
swaps the component of s in G'[S₁ Δ S₂] between a set S₁ ⊇ {s, t} and a set S₂ missing {s, y, t}, breaks when an
even alternating s–t path exists in S₁ Δ S₂. Step 2 makes both unnecessary, because no set missing {s, y, t} can be
in the support.

## Exact check: family C2 on 6-vertex cores, m = 3 [exact computation]

`chain_m3b.py` loads the definitions of `chain_lemma/chain_check.py` (hp, subdivide) and `chain_m3.py` (cores,
canon) from their sources with `ast` (imports and `def`s only, since neither file has a `__main__` guard; nothing
is copied). Range: every connected core H on 6 vertices (112 classes), every edge orbit e of H, every set of
**exactly two** other edges of H, each subdivided once (family C2); G' has chain k = 0, 1 interior vertices and G
has k + 2, so m = 2 (control: the forward direction must fail somewhere) and m = 3 (the case proved above).
12,491 triples (H, e, S), one pair per m.

**Range limit.** m = 2..6, as CHAIN_LEMMA_M3.md ran, does **not** fit in 15 minutes for C2: a trial with
k = 0..4 (G up to chain 6) was stopped after 9.5 min wall without finishing. The DD time is dominated by the
longest chains. So the largest range that fits for family C2 on 6-vertex cores is **m ≤ 3** (and m = 3 alone
takes about 66 s).

| n | family | m | pairs | HH | HN (forward failure) | NH (converse failure) | NN |
|---|---|---|---|---|---|---|---|
| 6 | C2 | 2 | 12,491 | 8,980 | **1,139** | 0 | 2,372 |
| 6 | C2 | 3 | 12,491 | 9,824 | **0** | 0 | 2,667 |

So at m = 3 there are no forward failures, as the proof requires, while m = 2 fails on 1,139 pairs, so the threshold
is sharp in this family too. The converse holds on every pair.

Pair counts for m = 3 per family and n, across both documents:

| n | family | m = 3 pairs | source |
|---|---|---|---|
| 2..5 | A, B, C (t-ef5c43f6a2) | 1,109 | CHAIN_LEMMA.md |
| 6 | A | 477 | CHAIN_LEMMA_M3.md |
| 6 | C1 | 3,587 | CHAIN_LEMMA_M3.md |
| 7 | A | 5,879 | CHAIN_LEMMA_M3.md |
| 6 | C2 | 12,491 | this document |

## Rerun

`python3 -IB chain_m3b.py > chain_m3b.log` (from this directory). **82 s wall (324 CPU-s in 4 worker processes; 4 cores, load ~8 from other jobs), peak RSS 20 MB** (parent 19 MB, largest worker 16 MB). A second run gave a byte-identical log. The wall/RSS line goes to stderr,
so the log is deterministic (`pool.map` keeps the job order).
