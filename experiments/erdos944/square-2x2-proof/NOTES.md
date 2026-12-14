# Erdős #944: squareGraph s 2 2 — every (s²+1)-set spans ≥ s edges

Task t-286f83a881. **Status.**
- **Proved for 2 ≤ s ≤ 9** (computer-assisted). The paper reduction L5 (§5) turns the theorem into a
  finite search over the maximal independent sets of size ≥ s²−s+2. `reduction_check.py` runs that
  search for s = 2..8 in about 30 s, and `reduction_check.py 9` adds s = 9 in about 3 more minutes
  (standard library). In particular s = 5..9 are new.
- **Not proved for general s.** L1–L5 are proved on paper for all s. The open step is the
  classification of the non-tile maximal independent sets of size ≥ s²−s+2, together with their
  outside degrees (§7).

Files (standard library only, `python3 -B <file>`):
- `check.py`: L1–L4 and the tile partition for s = 2..8, plus every numbered remark in §8 (under 1 s).
- `reduction_check.py [smax]`: the computation in §6 (s = 2..8 by default, about 30 s; smax = 9 takes about 3.5 min).
- `indep_check.py`: independent recount of the §6 classes for s = 2..8, plus the direct minimum of e(T) for s = 2, 3 (see REPRODUCE.md).

Currently `check.py` ends with "remarks (a)-(d) of NOTES §8: ok", and `reduction_check.py` ends with "theorem holds for s=8"
(or s=9 with argument 9).

Labels: **[paper]** = proved on paper here, **[comp]** = checked by the named script.

## 0. Statement

G = G_s = `squareGraph s 2 2` on Z_N, N = 4s²+1. Here x ~ y iff x ≠ y and
y − x ≢ i + 2s·j (mod N) for all |i|, |j| ≤ s − 1. Let D = {i + 2sj : |i|, |j| ≤ s−1} ⊂ Z_N.

**Theorem.** For s ≥ 2, every T ⊂ Z_N with |T| = s²+1 spans at least s edges of G.
Proved here for 2 ≤ s ≤ 9 (L5 [paper] + §6 [comp]). Open for s ≥ 10.

`Hyp944 G q m r` (ErdosSwarm/Erdos944LargeK.lean) says three things: |V| = qm+1; after deleting
any ≤ r edges, every independent set has ≤ q vertices; and G − v is m-colourable for all v.
With q = s², m = 4, r = s−1, the middle clause is exactly the Theorem: a (s²+1)-set spanning
≤ s−1 edges would be independent after deleting those edges. The last clause is L3. So
`Hyp944 (squareGraph s 2 2) (s²) 4 (s−1)` holds for 2 ≤ s ≤ 9, on paper plus computation; this is
not Lean-checked. The task statement derives k = 5 and k = 14 for r = s−1 from it, i.e. for
r = 1..8. That gluing step is not re-checked here.

Earlier computation (founder, t-c6ef38fe42) covered s = 2, 3, 4.

## 1. L1: G is a 4s-regular circulant [paper; comp: check.py]

Let B = {2s² + t : −s+1 ≤ t ≤ s} (the 2s residues nearest N/2) and F = B ∪ 2s·B.

*Claim.* Z_N \ D = F, |F| = 4s, B ∩ 2sB = ∅. So x ~ y ⟺ x − y ∈ F.

*Proof.* The integers i + 2sj with |i|, |j| ≤ s−1 lie in [−(2s²−s−1), 2s²−s−1] ⊂ (−N/2, N/2)
and are pairwise distinct: if (i−i') = −2s(j−j') with |i−i'| ≤ 2s−2 then j = j'. So
|D| = (2s−1)², membership in D is decided on the representative in (−N/2, N/2), and
|Z_N \ D| = 4s. The representatives of B have absolute value ≥ 2s²−s+1, so B ∩ D = ∅.
Since 4s³ = s(N−1) ≡ −s, we have 2s(2s²+t) ≡ s(2t−1). So 2sB = {±s, ±3s, …, ±(2s−1)s}, with
representatives of absolute value ≤ 2s²−s. An odd multiple of s is never i + 2sj with |i| ≤ s−1,
so 2sB ∩ D = ∅. Also B ∩ 2sB = ∅ by the sizes of the representatives. |B| = |2sB| = 2s, so
F = Z_N \ D. ∎

Multiplying by 2 (an automorphism of Z_N) maps B onto O := {±1, ±3, …, ±(2s−1)}, because
2(2s²+t) = 2t − 1 + N. So **G ≅ G' := Cay(Z_N, O ∪ 2sO)** via x ↦ 2x. Also (2s)⁻¹ = −2s, since
4s² ≡ −1. From here on we work in G'.

## 2. L2: the grid model of G' − v [paper; comp: check.py]

Fix any v ∈ Z_N. Each x ≠ v is uniquely x = v + 1 + a + 2sb with 0 ≤ a, b ≤ 2s−1
(the window). Write x = (a, b). Then two window points are adjacent in G' iff one of:

- **R1** same row (b = b'), a − a' odd;
- **R2** (a, b) and (a', b+1) with a' < a and a − a' odd;
- **R3** (a, 2s−1) and (a', 0) with a' ≤ a − 2 and a − a' even;
- **C1** same column (a = a'), b − b' odd;
- **C2** (a, b) and (a−1, b') with b' < b and b − b' odd;
- **C3** (0, b) and (2s−1, b') with b' ≤ b − 2 and b − b' even.

*Proof.* Let Δa = a'−a, Δb = b'−b, so |Δa|, |Δb| ≤ 2s−1 and d = Δa + 2sΔb lies in
[−(N−2), N−2]. Then d ∈ O (mod N) iff d = o or d = o ± N for an odd o with |o| ≤ 2s−1.
d = o forces Δb = 0 (R1) or Δb = ±1 with the sign condition (R2). Here |Δb| ≥ 2 gives |d| ≥ 2s+1.
d = o + N forces Δb = 2s−1 and Δa ≥ 2 even (R3), and d = o − N is the mirror case. For 2sO use
d ∈ 2sO ⟺ −2s·d ∈ O and −2s·d ≡ Δb − 2sΔa. That is the same analysis with (Δa, Δb) replaced
by (Δb, −Δa), which gives C1, C2, C3. ∎ (`check.py` compares all pairs for s ≤ 8.)

Row-helix and column-helix picture: G' = Cay(Z_N, O) ∪ Cay(Z_N, 2sO). Each is "odd distance
≤ 2s−1" along a cycle of odd length N, walked in steps of 1 (rows) or of 2s (columns).

## 3. L3: K4 cells, α(G) = s² [paper; comp: check.py]

The window splits into s² **cells** c(l,k) = {2l, 2l+1} × {2k, 2k+1}. Each cell is a K4:
00–10 and 01–11 by R1, 00–01 and 10–11 by C1, (2l+1,2k+1)–(2l,2k) by C2, and
(2l+1,2k)–(2l,2k+1) by R2. Here a point's *type* is (a mod 2, b mod 2).

*Corollary.* α(G) ≤ s². Given an independent set I, choose v ∉ I. Then I meets each of the
s² cells at most once. The four parity classes are independent: no rule joins two points of
the same type. Each class is a translate of the tile 2·{i + 2sj : 0 ≤ i, j < s}. So
α(G) = s², and Z_N \ {v} is the disjoint union of 4 tiles (G − v is 4-colourable).

## 4. L4 = (B): an outside vertex sees ≥ s vertices of a tile [paper; comp: check.py]

Every tile translate is the type-00 class of the window with v = (tile corner) − 1. Take x
outside it. If x has type 01, C1 joins it to the s tile points of its column. If x has type 10,
R1 joins it to the s tile points of its row. If x = (a, b) has type 11 and b < 2s−1, R2 joins it
to the (a+1)/2 tile points (a' < a, b+1) and to the (2s−1−a)/2 tile points (a'' > a, b−1),
s in all. If b = 2s−1, C2 joins it to the s tile points (a−1, b' < b). If x = v, then
v − (v+1+2α) = −(2α+1) ∈ O for α = 0..s−1, which gives s neighbours. Equality holds at x = (2s−1, 2s−1). ∎


## 5. L5: reduction to large maximal independent sets [paper]

*Lemma L5.* Let s ≥ 2. Suppose T ⊂ Z_N has |T| = s²+1 and e(T) ≤ s−1. Then there exist an
automorphism φ of G of the form x ↦ ux + t (u ∈ {±1, ±2s}, t ∈ Z_N) and a maximal independent set M
of G with 0 ∈ M, such that, writing δ = s² − |M|, the image φ(T) is (M \ R) ∪ X where
1. 0 ≤ δ ≤ s−2, i.e. |M| ≥ s²−s+2;
2. c := |X| satisfies max(1, δ+1) ≤ c ≤ s−1, X ∩ M = ∅, R ⊂ M and |R| = c−1−δ;
3. every x ∈ X has at least one neighbour in M \ R, and d_M(x) ≤ s−1−δ;
4. e(T) = e(X) + Σ_{x∈X} |N(x) ∩ (M \ R)|.

*Proof.* Let I be a maximum independent subset of T and X = T \ I, c = |X|. Every x ∈ X has a
neighbour in I, otherwise I ∪ {x} would be a larger independent subset. Those edges are distinct
for distinct x, so c ≤ e(T) ≤ s−1. Also c ≥ 1 because α(G) = s² (L3). Extend I to a maximal
independent set M of G. Then s² ≥ |M| ≥ |I| = s²+1−c ≥ s²−s+2, which gives 1. Also c ≥ δ+1.
Each x ∈ X has a neighbour in I ⊂ M, so x ∉ M. Put R = M \ I, so |R| = |M| − |I| = c−1−δ, giving 2.
I is independent, so the edges of T are those inside X and those between X and I, giving 4.
In 4 each of the c terms of the sum is ≥ 1 and the total is ≤ s−1, so each term is ≤ s−c. Hence
d_M(x) ≤ d_I(x) + |R| ≤ (s−c) + (c−1−δ) = s−1−δ, giving 3. Finally, x ↦ ux+t is an automorphism
of G for u ∈ {±1, ±2s}: u·D = D, since 2s(i + 2sj) = 2si + 4s²j ≡ −j + 2s·i. Choose t to move a
vertex of M to 0, and apply the same map to T. ∎

*Corollary (tiles) [paper].* If M is a tile translate (|M| = s², δ = 0), then by L4 every x ∉ M has
d_M(x) ≥ s > s−1−δ, so condition 3 fails and no X exists. **So a counterexample T can only come from
a non-tile maximal independent set M of size ≥ s²−s+2.** In the language of the task: if T's
maximum independent subset lies in a tile, then e(T) ≥ c(s−c+1) ≥ s.

## 6. Computation: the theorem for 2 ≤ s ≤ 9 [comp: reduction_check.py]

`reduction_check.py` does the search that L5 makes finite.
1. **Classification.** It enumerates the maximal independent sets of G of size ≥ s²−s+2 that contain
   0, by Bron–Kerbosch with pivoting on the near graph. The search is pruned by the cell bound
   |R| + #{K4 cells meeting P} (L3, window v = 0). It then reduces them modulo x ↦ ux+t, u ∈ {±1, ±2s}.
2. **Search.** For each class representative M and each c in condition 2, it runs over all c-subsets
   X of {x ∉ M : d_M(x) ≤ s−1−δ}. For each X it runs over all R ⊂ M with |R| = c−1−δ, up to the part
   of R outside N(X), which changes neither e nor condition 3. It keeps only (X, R) satisfying
   condition 3 and computes e(T) by 4. It asserts min e(T) ≥ s.

By L5, any counterexample would appear in this search with e(T) ≤ s−1. The script finds none, so
the Theorem holds for these s. Output of `python3 -B reduction_check.py 9` (s ≤ 8 about 30 s, s = 9 about 3 min):

| s | classes of maximal independent sets of size ≥ s²−s+2, by size | min e(T) in the search |
|---|---|---|
| 2 | 1: {4: 1} (the tile) | none (no T exists) |
| 3 | 2: {9: 1, 8: 1} | 3 |
| 4 | 3: {16: 1, 15: 1, 14: 1} | 4 |
| 5 | 6: {25: 1, 24: 2, 23: 2, 22: 1} | 5 |
| 6 | 15: {36: 1, 35: 2, 34: 4, 33: 2, 32: 6} | 6 |
| 7 | 35: {49: 1, 48: 3, 47: 6, 46: 6, 45: 9, 44: 10} | 7 |
| 8 | 75: {64: 1, 63: 3, 62: 9, 61: 10, 60: 16, 59: 14, 58: 22} | 8 |
| 9 | 193: {81: 1, 80: 4, 79: 12, 78: 19, 77: 27, 76: 27, 75: 28, 74: 75} | 9 |

In every case the only class of size s² is the tile (asserted by the script), and the bound s is
attained for s ≥ 3. The script also prints the minimum outside degree min_{x∉M} d_M(x) for each δ.
It is s for the tile (L4) and 1 for every δ ≥ 1. An independent C
implementation (scratch, not part of this folder) gave the same class counts and minima for s ≤ 8.
`python3 -B reduction_check.py 6` runs s ≤ 6 in under a second.

## 7. Where the proof for all s stops

L1–L5 hold for every s. What is missing is a paper version of §6 for general s:

**Open claim (C).** For every non-tile maximal independent set M with |M| = s² − δ ≥ s²−s+2, every
admissible (X, R) in L5 has e(X) + Σ_{x∈X} d_{M\R}(x) ≥ s.

The computed classes suggest how to prove (C). Classes exist for every δ from 1 to s−2, and their
number grows (1, 2, 3, 6, 15, 35, 75, 193). For s ≤ 9 and every δ ≥ 1 some class has an outside
point with d_M(x) = 1 [comp: reduction_check.py prints the minimum by δ]. So (C) cannot follow
from a uniform bound d_M(x) ≥ s−c+1. It needs the joint effect of removing R and of edges inside X. Two ingredients
look necessary.
- *Structure.* In the cell model (L2/L3, window v ∉ T) a non-tile M of size ≥ s²−s+2 should be a
  tile in which some full cell rows (or cell columns) are "flipped" (type 00 replaced by type 10,
  resp. 01). Each flip of a line that has an unflipped line before it creates conflicts through the
  wrap rules R3/C3, and those cost points. The s = 4 example in §8(a) is the tile [1,4] × [2,5]
  with its row j = 4 moved to row j = 0, plus the point (0, 0). This is the founder's "defective" family. Its exact description is not proved.
- *The wrap is essential.* Without R3/C3 the statement is false (§8(d)). So any proof of (C) must use
  the twist: N is odd, and the row helix and the column helix each reverse parity once around.

The founder's suggested counting, (k+2)(f−k) ≥ s for a defective M, is exactly what condition 3 and
item 4 of L5 require once the outside degrees of each defective family are known.

## 8. Remarks [comp: check.py]

(a) Extremal sets (exactly s edges) that contain **no** tile translate exist, so the extremal
configurations are not all "tile + 1 point": at s = 3, {0,1,2,3,13,14,15,25,26,27} and
{0,2,4,…,18}; at s = 4, {0,1,2,3,4,17,18,19,20,25,26,27,28,41,42,43,44}. In (i, j) coordinates
(x = i + 2sj) the s = 4 set is rows j = 2, 3, 5 with i = 1..4, plus row j = 0 with i = 0..4.
(Scratch exhaustive search, not reproduced here, found no other such class at s = 4 among sets
containing 0. This is not used anywhere.)

(b) The progression {0, 2, …, 2s²} spans s edges only for s = 3. For s = 2..10 its edge counts are
7, 3, 39, 6, 120, 10, 274, 15, 525.

(c) The progression at s = 3 has maximum degree 2 < s, so an induction that removes a vertex of
degree ≥ s cannot work.

(d) Without the wrap rules R3/C3 the grid model has bad sets: at s = 2,
{(0,0),(1,0),(3,1),(1,2),(3,3)} spans 1 edge; at s = 3,
{(0,0),(1,0),(2,0),(4,1),(0,2),(2,2),(4,3),(0,4),(2,4),(4,5)} spans 2 edges. With R3/C3 both span
≥ s edges, as the Theorem requires.
