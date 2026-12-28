# CHAIN LEMMA: shortening a degree-2 chain by 2, in both directions (t-ef5c43f6a2)

Part of PRIORITY t-b90d515265, following t-e0d3fbef77 (REACH2_CLOSE.md). That task proved the forward direction
(G' h-perfect ⇒ G h-perfect, for m ≥ 4). This note proves the **converse for every m ≥ 2** [paper proof]. It checks
both directions exactly on 5,545 pairs (G', G) [exact computation]. It also records that the forward direction
**fails at m = 2** [exact computation] and is **[open] at m = 3**.

## Definitions

HSTAB(G) = {x ≥ 0 : x(K) ≤ 1 for every maximal clique K, x(C) ≤ (|C|−1)/2 for every odd hole C}. This is the same
definition as REACH2_CLOSE.md and `census.py`. G is h-perfect iff HSTAB(G) = STAB(G). STAB(G) ⊆ HSTAB(G) always.

A *chain* is an induced path s = x₀, x₁, …, x_m, x_{m+1} = t whose interior vertices x₁..x_m have degree 2 in G
(s = t is allowed). *Shortening it by 2 at i* (1 ≤ i < m) means: delete a = x_i and b = x_{i+1}, and add the edge
uv with u = x_{i−1}, v = x_{i+2}. The result is G'. It is a simple graph exactly when u ≠ v and uv ∉ E(G). That
always holds when m ≥ 3 and one of u, v is interior, except in the case s = t, m = 3. For m ≥ 4, every i gives an
isomorphic G', namely the same graph with a chain of m − 2 interior vertices. REACH2_CLOSE uses i = 2.

**Lemma 0 (odd cycles) [paper proof, standard].** Every odd cycle C of G, induced or not, satisfies x(C) ≤ (|C|−1)/2
on HSTAB(G).
*Proof.* Induct on |C|. If C has no chord, it is an odd hole, or a triangle and so inside a maximal clique. If C has a
chord pq, then pq splits C into an odd cycle C₁ through pq, shorter than C, and an even cycle C₂ through pq. The path
P = C₂ − {p, q} has an even number |C₂| − 2 of vertices. Consecutive pairs along P are edges, so they cover P by
(|C₂|−2)/2 edges, and each edge gives x ≤ 1 for its pair. Hence x(C) = x(C₁) + x(P) ≤ (|C₁|−1)/2 + (|C₂|−2)/2
= (|C|−1)/2, since |C| = |C₁| + |C₂| − 2. ∎

## Converse [paper proof]

Lean checks the converse in `ErdosSwarm.Erdos530ChainShorten`. The original paper proof of the forward direction covered m ≥ 4 and left m = 3 open. [CHAIN_LEMMA_M3B.md](CHAIN_LEMMA_M3B.md) settled m = 3, and `ErdosSwarm.Erdos530ChainForward` now proves the forward direction for m ≥ 3 in Lean.

For $s\ne t$ and $m\ge1$ interior vertices, `ErdosSwarm.Erdos530ChainParity` Lean-checks the parity statement: h-perfection of $H$ plus the path depends only on the parity of $m$ (`hPerfect_addPath_parity`).

**Theorem.** Let a, b be adjacent vertices of degree 2 in G, with other neighbours u ~ a and v ~ b, where u ≠ v and
uv ∉ E(G). Let G' = G − {a, b} + uv. If G is h-perfect, then G' is h-perfect.
In particular, this holds for every shortening by 2 of a chain with m ≥ 2 interior vertices whose result is simple.
That covers every m ≥ 4, every m = 3 except s = t, and m = 2 when s ≠ t and st ∉ E(G).

*Proof.* Let z' ∈ HSTAB(G'). Define z on V(G) by z = z' on V(G'), z_a = 1 − z'_u and z_b = z'_u.

1. **z ∈ HSTAB(G).**
   - *Nonnegativity.* z'_u ≤ 1, because uv lies in a maximal clique of G'.
   - *Cliques through a or b.* a and b have degree 2, and u ≁ b, a ≁ v (else deg > 2 or u = v). So these maximal
     cliques are exactly the edges ua, ab and bv. Then z_u + z_a = 1, z_a + z_b = 1, and z_b + z_v = z'_u + z'_v ≤ 1
     by the clique of G' containing uv.
   - *Other maximal cliques of G.* They avoid a and b. G − {a, b} is a spanning subgraph of G', so each such clique
     is a clique of G' and lies in a maximal clique of G'. Its inequality follows.
   - *Odd holes C through a or b.* Since a and b have degree 2, C contains the path u, a, b, v. C' = C − {a, b} + uv
     is a cycle of G' of odd length |C| − 2 ≥ 3. Lemma 0 in G' gives z'(C') ≤ (|C'|−1)/2, so
     z(C) = z'(C') + z_a + z_b = z'(C') + 1 ≤ (|C|−1)/2.
   - *Odd holes C avoiding a and b.* C is an odd cycle of G' (possibly with uv as a chord), and Lemma 0 in G' applies.
2. **Decompose.** G is h-perfect, so z = Σ λ_S 1_S with λ_S > 0 over stable sets S of G and Σ λ_S = 1. Each
   tight edge row holds with equality, so z_u + z_a = 1 and z_a + z_b = 1. Hence every S in the support contains
   exactly one of u, a and exactly one of a, b. So u ∈ S ⇒ a ∉ S ⇒ b ∈ S ⇒ v ∉ S. Therefore S − {a, b} never
   contains both u and v, and it is stable in G'.
3. **Project.** z' = Σ λ_S 1_{S−{a,b}} ∈ STAB(G').

So HSTAB(G') ⊆ STAB(G'). ∎

*Which forward cases this covers (criterion 2).* The forward proof in REACH2_CLOSE.md splits a **vertex** z of
HSTAB(G) into Case A (a tight interior pair), Case B (a zero interior coordinate) and the perturbation case. The
converse lifts an **arbitrary point** z' of HSTAB(G'), vertex or not. After the lift, z always has the tight pairs
ua and ab, so it always falls in the situation of Case A. Case B and the perturbation case never arise. The lift
handles every point uniformly, including z'_u = 0 (then z_a = 1) and z'_u = 1 (then z_b = 1 and z'_v = 0). It also
needs no m ≥ 4: it uses only deg a = deg b = 2, u ≠ v and uv ∉ E(G). The case s = t is covered whenever G' is simple.

*Contrapositive, used for NOT verdicts.* If G' is not h-perfect, neither is G. The lift above maps a fractional
point z' ∈ HSTAB(G') − STAB(G') to z ∈ HSTAB(G). If z were in STAB(G), steps 2–3 would put z' in STAB(G'), so z is a
certificate on G. This is exactly the lift REACH2_CLOSE used for 66/71 (`lift7.log`: x_b = 1 − x_a, x_c = x_a).

## Both directions together

| m (interior vertices of the chain in G) | G' h-perfect ⇒ G h-perfect | G h-perfect ⇒ G' h-perfect |
|---|---|---|
| m ≥ 4 | **yes** [paper proof, REACH2_CLOSE.md] | **yes** [paper proof, above] |
| m = 3 | [open]; no counterexample on the 1,109 pairs below | **yes** (s ≠ t) [paper proof] |
| m = 2 | **no**: 68 counterexamples below, e.g. G' = K₄, G = K₄ with one edge replaced by a path with 2 interior vertices (an odd subdivision of K₄) [exact computation] | **yes** (st ∉ E, s ≠ t) [paper proof] |

So for chains with ≥ 4 interior vertices, chain suppression is an **exact equivalence**: G is h-perfect iff the
reduced graph is. The m = 2 failure shows that the forward hypothesis m ≥ 2 + 2 cannot be dropped to m = 2.

## Exact check [exact computation]

`chain_lemma/chain_check.py` (stdlib; `chain_lemma/hdd.py` is a copy of t-e0d3fbef77's `reach2_close/hdd.py`, which is
pending review, with only its path setup changed; it imports the accepted `terminal-census/census.py` for cliques and
odd holes). It decides h-perfection by complete double-description vertex enumeration of HSTAB with integer rays.
Every verdict is cross-checked inside the run:
- "h-perfect": the vertex set equals the set of all stable sets (count from an independent recursion, plus a stability
  check of each vertex).
- "not h-perfect": a fractional vertex satisfies every clique and hole row exactly (Fractions).

**Range.** Core graphs H are all 30 connected graphs on 2–5 vertices up to isomorphism (1, 2, 6, 21 by n). The
program takes each edge orbit e of H, with brute-force canonical forms. For k = 0..4, G'_k replaces e by a path with k
interior vertices, and G_k by one with k + 2. So the chain of G has m = k + 2 = 2..6 interior vertices, and G' is G
shortened by 2. The other edges of H are:
- family A: all unchanged (345 pairs);
- family B: n ≤ 4, every nonempty subset of them subdivided once (510 pairs);
- family C: n = 5, every set of 1 or 2 of them subdivided once (4,690 pairs).

The largest graphs have 5 + 2 + 6 = 13 vertices. Pairs are not deduplicated across families.

**Result** (`chain_lemma/chain_check.log`): 5,545 pairs (G', G). The (hp(G'), hp(G)) counts are
(F,F) 442, (T,F) 68, (T,T) 5,035 and (F,T) 0.
- **Converse: no counterexample**, as the theorem says.
- **Forward: all 68 failures have k = 0** (m = 2), and none have m = 3..6.

The log lists every failure. Family A gives 10, including K₄ → K₄ with one edge doubly subdivided, and K₅, from
G' = H itself.

**Rerun.** `cd chain_lemma && python3 -B chain_check.py 4 > chain_check.log`. stdout is byte-identical across two
runs (sha256 fca141be…7bddc). The CPU and peak RSS line goes to stderr: 58–68 CPU-s, ~1:05 wall, peak RSS 16–17 MB.

## Effect on REACH2_CLOSE verdicts

No verdict changes. What changes is the method available.
- **66/71 NOT h-perfect**: it now also follows from the converse and the reduced 18/23 graph's fractional vertex
  (`red.log`) [paper proof + exact computation]. The direct certificate on the 66-site atom (`lift7.log`,
  census.check_point) stays as the independent check. It is the theorem's lift made explicit.
- **24/29, 24/30, 79/84 h-perfect**: unchanged; they use the forward lemma (all steps have m ≥ 4).
- **139/153 → 63/77**: by the equivalence, deciding the 63/77 reduction decides 139/153 in **both** directions. A
  fractional vertex of 63/77 would be a NOT verdict for 139/153 without a separate lift. This matters for t-0a91a01822.
- 19/33, 25/44, 24/41 and 30/41 have no chain with ≥ 4 interior vertices, so nothing changes for them. A chain
  with 2 or 3 interior vertices can still be shortened to prove **NOT** h-perfect via the converse, but never to prove
  h-perfect (m = 2 fails; m = 3 is [open]).
