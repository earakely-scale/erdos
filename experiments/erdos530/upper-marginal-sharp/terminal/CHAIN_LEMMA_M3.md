# CHAIN LEMMA at m = 3: forward direction (t-5bc711624e)

Part of PRIORITY t-b90d515265, following t-ef5c43f6a2 (CHAIN_LEMMA.md) and t-e0d3fbef77 (REACH2_CLOSE.md).
Definitions (HSTAB, chain, shortening by 2) are those of CHAIN_LEMMA.md.

**Verdict.** Forward at m = 3 (G has a chain s, x₁, x₂, x₃, t with s ≠ t; G' = G with it shortened to s, y, t; if
G' is h-perfect then G is h-perfect): **[open]**. No counterexample exists among the 11,052 m = 3 pairs checked so far
(1,109 of t-ef5c43f6a2's 5,545 pairs, on cores with ≤ 5 vertices, plus 4,064 here on 6-vertex cores and 5,879 on
7-vertex cores) [exact computation]. Two of the
three cases of the m ≥ 4 proof carry over to m = 3 [paper proof]; the third one breaks, and the exact missing step is
named below. So the forward threshold stays at **m ≥ 4** as a theorem; m ≥ 3 is [conjectured].

## Which parts of the m ≥ 4 proof work at m = 3 [paper proof]

Let z be a vertex of HSTAB(G). The interior chain vertices x₁, x₂, x₃ appear only in their nonnegativity rows, the
edge rows sx₁, x₁x₂, x₂x₃, x₃t, and the *chain holes* (odd holes containing the whole chain).

- **Case A (z_{x_i} + z_{x_{i+1}} = 1 for i = 1 or 2).** The REACH2_CLOSE argument goes through verbatim, except
  for its remark "no new triangle because m ≥ 4". At m = 3 and i = 1, G'' = G − {x₁, x₂} + sx₃ (≅ G') gets the new
  triangle {s, x₃, t} exactly when st ∈ E(G). Then the 5-hole s x₁ x₂ x₃ t of G maps onto that triangle, a maximal
  clique of G'' (x₃ has degree 2). Its row holds: z_s + z_{x₃} + z_t = z(C) − (z_{x₁} + z_{x₂}) ≤ 2 − 1 = 1. The
  edge st and the edge x₃t are no longer maximal cliques of G'', but their rows are implied by the triangle row. Every
  other odd hole of G'' through x₃ uses s x₃ t, so it is the image of a chain hole of G with |C| ≥ 7 and the
  "2 shorter" bound applies. Holes avoiding x₃ are holes of G − chain. The extension of the stable sets of G'' and
  the marginal matching use only x_{i−1}, x_i, x_{i+1}, x_{i+2}, which exist for i = 1, 2 when m = 3 (x₀ = s, x₄ = t).
  i = 2 is symmetric.
- **Case B (z_{x_i} = 0 for some i).** Unchanged: it never uses m (G − chain is an induced subgraph of G').
- **Perturbation case: this is where m ≥ 4 is used.** At m ≥ 4 the direction e_{x₂} − e_{x₃} avoids the rows sx₁ and
  x_m t. At m = 3, the only directions supported on the chain are δ = (δ₁, δ₂, δ₃); the row sx₁ (if tight) forces
  δ₁ = 0, the row x₃t (if tight) forces δ₃ = 0, and a tight chain hole forces δ₁ + δ₂ + δ₃ = 0. If any one of those
  three rows is slack, a nonzero δ survives and z is not a vertex. So a vertex not covered by Cases A and B has
  (★) z > 0 on the chain, z_{x₁} + z_{x₂} < 1, z_{x₂} + z_{x₃} < 1, z_s + z_{x₁} = 1, z_{x₃} + z_t = 1, and some
  chain hole tight.

## The missing step [open]

For z in (★), project to G' by z'_y = z_{x₁} + z_{x₂} + z_{x₃} − 1 (z' = z elsewhere).

1. z' ∈ HSTAB(G') [paper proof]. z'_y ≥ 0: a tight chain hole C, |C| = 2r + 1, gives z_{x₁} + z_{x₂} + z_{x₃} =
   r − z(C − chain) ≥ r − (r − 1) = 1, covering the even path C − chain (2r − 2 vertices) by r − 1 edges. Row sy:
   z_s + z'_y = 1 − z_t + z_{x₂} ≤ 1 since z_{x₂} ≤ 1 − z_{x₃} = z_t; row yt is symmetric. If st ∈ E, the triangle
   row is z(s x₁ x₂ x₃ t) − 1 ≤ 1. Chain holes: z'(C') = z(C) − 1 ≤ (|C'| − 1)/2. Other rows are unchanged.
2. So z' = Σ λ_S 1_S over stable sets of G' (G' is h-perfect). Lift: S ∋ y gets {x₁, x₃}; every other S gets
   exactly one of x₁ (needs s ∉ S), x₂, x₃ (needs t ∉ S). The required masses are a₁ = z_{x₁} − z'_y =
   1 − z_{x₂} − z_{x₃} ≥ 0 on x₁, a₂ = z_{x₂} on x₂, a₃ = 1 − z_{x₁} − z_{x₂} ≥ 0 on x₃. By Hall's theorem
   (transportation form) this succeeds iff the sets containing s can be served by {x₂, x₃} (z_s ≤ a₂ + a₃ = 1 − z_{x₁} ✓),
   symmetrically for t (✓), and **μ_st ≤ z_{x₂}**, where μ_st is the mass of the sets containing both s and t.
3. Counting the sets that avoid y gives μ_st ≥ z_s + z_t − (1 − z'_y) = z_{x₂} under (★). So the lift works iff
   **some decomposition of z' has μ_st = z_{x₂} exactly**, i.e. every stable set in its support meets {s, y, t}.

**Missing step:** show that for z in (★) a decomposition of z' in which every set meets {s, y, t} exists (for
instance from the vertex property of z, or by choosing the decomposition on the face F = {x ∈ STAB(G') : z'-tight rows}).
At m ≥ 4 the extra interior vertex removes the need for it. If st ∈ E(G), (★) cannot occur: the 5-hole
s x₁ x₂ x₃ t would give 2 ≥ (z_s + z_{x₁}) + (z_{x₃} + z_t) + z_{x₂} = 2 + z_{x₂} > 2. So **the forward direction at
m = 3 holds whenever s ~ t** [paper proof]; the open case is s ≁ t.

## Exact check on 6- and 7-vertex cores [exact computation]

`chain_m3.py` loads the function definitions of `chain_lemma/chain_check.py` from its source with `ast` (imports and
`def`s only, because that file has no `__main__` guard; nothing is copied) and uses its `hp` (complete DD vertex
enumeration of HSTAB with the stable-set count cross-check) and `subdivide`. It adds its own core generator: connected
graphs on n vertices by adding a vertex to each (n−1)-vertex class, deduplicated by a canonical form that permutes only
inside refined degree classes. It reproduces the OEIS A001349 counts 1, 2, 6, 21, 112, 853 for n = 2..7.

Range: every connected core H on **6** vertices (112 classes), every edge orbit e of H, G' chain k = 0..4 interior
vertices (so G chain m = 2..6), families **A** (no other edge subdivided) and **C1** (exactly one other edge
subdivided once); and every connected core on **7** vertices (853 classes), family **A** only. Pair counts per m
(each m has the same number of pairs):

| n | family | pairs per m | m = 2: HH / HN / NN | m = 3 | m = 4 | m = 5 | m = 6 |
|---|---|---|---|---|---|---|---|
| 6 | A | 477 | 369 / 97 / 11 | 432 HH, 45 NN | 369 HH, 108 NN | 432 HH, 45 NN | 369 HH, 108 NN |
| 6 | C1 | 3,587 | 2,672 / 489 / 426 | 3,010 HH, 577 NN | 2,672 HH, 915 NN | 3,010 HH, 577 NN | 2,672 HH, 915 NN |
| 7 | A | 5,879 | 3,834 / 1,493 / 552 | 4,628 HH, 1,251 NN | 3,834 HH, 2,045 NN | 4,628 HH, 1,251 NN | 3,834 HH, 2,045 NN |

(HN = G' h-perfect, G not: a forward failure.) Total 20,320 pairs at n = 6 and 29,395 at n = 7. **Forward failures
occur only at m = 2** (586 + 2,079 pairs); none at m = 3..6. **The converse holds on every pair** (no NH), as CHAIN_LEMMA.md proves.

Not covered: family C1 at n = 7 and the two-subdivided-edge family at n = 6 do not fit the 15-minute budget (n = 6
A + C1 takes about 3 CPU-minutes, n = 7 A about 5; one or two subdivided edges multiply the work by about 7 and 40).
**Every connected core on 7 vertices fits for family A; with subdivided edges the largest n is 6.**

## Rerun

`python3 -IB chain_m3.py 7 > chain_m3.log` (from this directory). **8 min 27 s wall (505 CPU-s; 4 cores, load ~4
from other jobs), peak RSS 18 MB.** The cpu line goes to stderr, so the log is deterministic.

What this means for the chain reduction (`chain_reduce.py`, REACH2_CLOSE): it still may only shorten chains with
≥ 4 interior vertices, or with exactly 3 when the chain ends are adjacent.
