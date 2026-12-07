import ErdosSwarm.Erdos530Gap75.Main512

/-!
# Proof plan for `ℓ(N) < (24/25)·√N` at `N ≥ 2^1024` (Erdős #530)

The paper proof is `experiments/erdos530/upper-deletion-sharper/NOTES.md`, Theorem 1 and
§§2–5 ("Finite calculation for 24/25"). Its outer cover is the fixed `2/25` row of
`experiments/erdos530/upper-large-deficit/NOTES.md` (§§4–5, `R = 25/2`, `s = 2400`).
`PLAN.md` gives each lemma's source, dependencies, estimate and brief.

This file is **not** imported from the library root. Every `sorry` below is in a new lemma
of the plan. The target `visible_gap_96` is proved from those lemmas and from the accepted
`Erdos530Gap78.indepTail_holds`, so `lake env lean ErdosSwarm/Erdos530Gap96/Plan.lean`
reports only `declaration uses 'sorry'` warnings, and none of them for `visible_gap_96`.

Changes from the paper's finite calculation (§5), each discussed in `PLAN.md`:

* the refinement uses the **fixed** level `2^46` (the paper's `⌊2^46 y^(1/16)⌋` at `y = 1`).
  Every error term of (12) still decreases in `m`, and the accepted level-generic lemmas
  `leaf_count_of_level` and `fixed_card_le_of_level` give the count and the record bound;
* the record bound is `18·401/2^46 · m` (`fixed_card_le_of_level` with `ρ = 18/2^46`) instead
  of `32·401/2^46 · m`;
* the upper bound on `α` is the accepted `(1 + 52 m^(-1/8)) m` of
  `card_le_of_few_additiveQuadruples` instead of `(1 + 10⁻⁶) m`;
* the concentration step is the accepted tilted tail `IndepTail` (tilt `101/100`), not the
  bounded-differences bound of the paper, and the deletion probability is
  `δ = 163/2000 < 1 − (23/24)²` with the Hoeffding host `M = ⌊N/(1 − δ − η)⌋` of the earlier
  assemblies (not the paper's exact-size binomial mode).
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap103 (leaves adjacentPairs edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (IndepTail indepTail_holds)

noncomputable section

set_option exponentiation.threshold 1024

/- ## Constants (`upper-deletion-sharper/NOTES.md` §5) -/

/-- The outer deficit `σ = 2/25`: Sidon sets of size at least `(23/25)m` are covered. -/
def sigma : ℝ := 2 / 25

/-- The container width coefficient `A = 401` of the `2/25` row (`|C| ≤ 401m`; the row gives
`(1 + 4800σ)m = 385m`). -/
def width : ℝ := 401

/-- The fixed refinement level `L = 2^46`. -/
def level96 : ℕ := 2 ^ 46

/-- The record fraction `f = ρA` with `ρ = 18/2^46`: a leaf records at most `f·m` vertices. -/
def recFrac : ℝ := 18 / 2 ^ 46 * width

/-- The normalized log count of the leaves of one container, `ρA(1 − log ρ)`. -/
def refineRate : ℝ := 18 / 2 ^ 46 * width * (1 - Real.log (18 / 2 ^ 46))

/-- The deletion probability `δ = 163/2000`; `1 − δ − η > (23/24)²`. -/
def delta : unitInterval := ⟨163 / 2000, by constructor <;> norm_num⟩

/-- The host slack `η = 10⁻⁹` for the Hoeffding tail of the host size. -/
def eta : ℝ := 1 / 10 ^ 9

/-- The tilt of the tail bound `IndepTail`. -/
def tilt : ℝ := 101 / 100

/-- The host `M = ⌊N/(1 − δ − η)⌋`. -/
def host96 (N : ℕ) : ℕ := ⌊(N : ℝ) / (1 - (delta : ℝ) - eta)⌋₊

/-- `Q₄ = AmL³`, the bound on edge-free additive quadruples of a terminal graph (§2). -/
def quadBound (m : ℝ) : ℝ := width * m * (level96 : ℝ) ^ 3

/-- `V = 4AmL³` of (3). -/
def repBound (m : ℝ) : ℝ := 4 * width * m * (level96 : ℝ) ^ 3

/-- `J = 64 √m L^(3/2)` of (4). -/
def multBound (m : ℝ) : ℝ := 64 * Real.sqrt m * (level96 : ℝ) ^ (3 / 2 : ℝ)

/-- `P = 2^16 m^(3/2) L^(1/2)`, the bound on ordered solutions of `v + w = 2a` in `U` (§2). -/
def progBound (m : ℝ) : ℝ := 2 ^ 16 * m ^ (3 / 2 : ℝ) * (level96 : ℝ) ^ (1 / 2 : ℝ)

/-- The packing scale `H = 2^434 (m/2^512)^(7/8)` (§5). -/
def packScale (m : ℝ) : ℝ := 2 ^ 434 * (m / 2 ^ 512) ^ (7 / 8 : ℝ)

/- ## Counting functions -/

/-- `r_S(d)`: the representations `a − b = d` with `a, b ∈ S`. -/
def diffCount (S : Finset ℕ) (d : ℕ) : ℕ := ((S ×ˢ S).filter fun p => p.1 = p.2 + d).card

/-- The ordered representations `a + b = j` with `a, b ∈ S`. -/
def sumCount (S : Finset ℕ) (j : ℕ) : ℕ := ((S ×ˢ S).filter fun p => p.1 + p.2 = j).card

/-- The ordered solutions of `v + w = 2a` in `U`. -/
def progCount (U : Finset ℕ) : ℕ :=
  ((U ×ˢ U ×ˢ U).filter fun t => t.1 + t.2.1 = 2 * t.2.2).card

/- ## Kernel of Lemma 4 -/

/-- The tent `T_h(z) = (1 − |z|/h)₊/h` of integral one. -/
def tent (h z : ℝ) : ℝ := max 0 (1 - |z| / h) / h

/-- `W = T_{1/12}/4 + 3T_6/4`, with `W(0) = 25/8`. -/
def W96 (z : ℝ) : ℝ := tent (1 / 12) z / 4 + 3 * tent 6 z / 4

/- ## Stage A: the outer cover (`upper-large-deficit/NOTES.md` §§4–5, row `R = 25/2`) -/

/-- **A1.** The `R = 25/2, s = 2400` row: fewer than `2sσm = 4800σm` exceptional points.
Port of `Erdos530Gap103.exceptional_card_32` (row `R = 32, s = 62`) with the certificate of
`upper-large-deficit/check.py` for this row. -/
theorem exceptional_card_96 {M : ℕ} {S : Finset ℕ} (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma) :
    ((exceptional M sigma S).card : ℝ) < 4800 * sigma * Real.sqrt M := by
  sorry

/-- The fingerprints of the `2/25` row: containers of size at most `401m`. -/
def fingerprints96 (M : ℕ) : Finset (Finset ℕ) :=
  (host M).powerset.filter fun T =>
    (T.card : ℝ) ≤ 2 * fingerprintRate M sigma * Real.sqrt M ∧
    ((extension M T).card : ℝ) ≤ width * Real.sqrt M

/-- **A2.** The fingerprint lemma for the `2/25` row. Port of
`Erdos530Gap.exists_fingerprint_of_few_exceptions` (stated for `τ ≤ 1/100` and `96τm`). -/
theorem exists_fingerprint_96 {M : ℕ} {S : Finset ℕ} (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma)
    (hE : ((exceptional M sigma S).card : ℝ) < 4800 * sigma * Real.sqrt M) :
    ∃ T ∈ fingerprints96 M, T ⊆ S ∧ S ⊆ extension M T := by
  sorry

/-- **A3.** The fingerprint count. Port of `Erdos530Gap.fingerprint_count`. -/
theorem fingerprint_count_96 {M : ℕ} (hM : 2 ≤ M) :
    ((fingerprints96 M).card : ℝ) ≤ Real.exp (coverLog M sigma) := by
  sorry

/-- The cover of the `2/25` row. -/
def Cover96 : Prop :=
  ∀ {M : ℕ}, (2 : ℝ) ^ 512 ≤ Real.sqrt M →
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (coverLog M sigma) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ width * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M sigma ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C

/-- **A4.** The cover: `𝒞 = (fingerprints96 M).image (extension M)`, from A1–A3 and a
`seedSize`-element subset of a larger Sidon set. -/
theorem cover96 : Cover96 := by
  sorry

/- ## Stage B: the refinement at the fixed level `2^46` -/

/-- **B1.** The leaf of a Sidon set in a container of size at most `401m` records at most
`f·m` vertices (`fixed_card_le_of_level`, `ρ = 18/2^46`; pattern of `Erdos530Gap78/Refined.lean`). -/
theorem leaf96 {M : ℕ} {C I : Finset ℕ} (hn : (C.card : ℝ) ≤ width * Real.sqrt M)
    (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let L := (follow C level96 I).1.leaf
    L ∈ leaves C level96 ∧ L.follows I ∧ L.fixed ∪ L.live ⊆ C ∧ Disjoint L.fixed L.live ∧
      (L.fixed.card : ℝ) ≤ recFrac * Real.sqrt M := by
  sorry

/-- **B2.** The leaf count of one container (`leaf_count_of_level`, `ρ = 18/2^46`). -/
theorem leaf_count96 {M : ℕ} {C : Finset ℕ} (hn : (C.card : ℝ) ≤ width * Real.sqrt M) :
    ((leaves C level96).card : ℝ) ≤ Real.exp (refineRate * Real.sqrt M) := by
  sorry

open scoped Classical in
/-- **B3.** Terminal degrees are at most the level (`edge_degree_of_query_eq_none` on the state
of `follow_terminal_bounds`; the census `leaf_census` exports only the total). -/
theorem leaf_degree96 (C I : Finset ℕ) :
    let s := (follow C level96 I).1
    ∀ v ∈ s.live, (s.live.filter (s.leaf.graph.Adj v)).card ≤ level96 := by
  sorry

/-- **B4.** `α(G[U]) ≤ (1 + 52 m^(-1/8)) m` for a terminal graph; the copy of
`Erdos530Gap78.indepNum_le_of_quads` for `|U| ≤ 401m` and the level `2^46`. -/
theorem indepNum_le_96 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2)) :
    ((G.induce (U : Set ℕ)).indepNum : ℝ) ≤
      (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M := by
  sorry

/- ## Stage W: the terminal width `|U| − α < (25/2)λm` (§§2–4 at the finite parameters) -/

/-- **W1.** (3) and (4): the representation bounds of an independent set of a terminal graph. -/
theorem rep_bounds {M : ℕ} {U S : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M) (hS : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ))
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2)) :
    (∑ d ∈ (range (M + 1)).filter (0 < ·), ((diffCount S d).choose 2 : ℝ)) ≤
        repBound (Real.sqrt M) ∧
      (∀ d, 0 < d → (diffCount S d : ℝ) ≤ multBound (Real.sqrt M)) ∧
      ∀ j, (sumCount S j : ℝ) ≤ multBound (Real.sqrt M) := by
  sorry

open scoped Classical in
/-- **W2.** The progression bound `P` on all of `U` (§2, energy identity and Cauchy–Schwarz). -/
theorem prog_bound {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2)) :
    (progCount U : ℝ) ≤ progBound (Real.sqrt M) := by
  sorry

open scoped Classical in
/-- **W3.** The distance packing lemma (7). -/
theorem distance_packing {M : ℕ} {U S B : Finset ℕ} {G : SimpleGraph ℕ} {H : ℝ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M) (hS : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ))
    (hB : B ⊆ U \ S) (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    (hH : 1 ≤ H) (hBJ : 2 * (B.card : ℝ) * multBound (Real.sqrt M) ≤ H ^ 2) :
    ∃ Good ⊆ B ×ˢ S,
      (((B ×ˢ S) \ Good).card : ℝ) ≤
          8 * (B.card : ℝ) ^ 2 * multBound (Real.sqrt M) * S.card / H ^ 2 +
          B.card * level96 * (1 + 300 * multBound (Real.sqrt M) + 8 * H) +
          48 * progBound (Real.sqrt M) + 100 * quadBound (Real.sqrt M) ∧
      ∀ d, 0 < d →
        (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤ if 0 < diffCount S d then 0 else 2 := by
  sorry

/-- **W4.** The energy inequality (8) for the discarded incidences of W3. -/
theorem energy_inequality {M : ℕ} {S B : Finset ℕ} {Good : Finset (ℕ × ℕ)} {R D V : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hS : S ⊆ host M) (hB : B ⊆ host M) (hdisj : Disjoint B S)
    (hGood : Good ⊆ B ×ˢ S) (hbad : (((B ×ˢ S) \ Good).card : ℝ) ≤ D)
    (hpack : ∀ d, 0 < d →
      (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤ if 0 < diffCount S d then 0 else 2)
    (hV : (∑ d ∈ (range (M + 1)).filter (0 < ·), ((diffCount S d).choose 2 : ℝ)) ≤ V) :
    let m := Real.sqrt M
    let y : ℕ → ℝ := fun v => R * ((v : ℝ) - 1 / 2) / M
    (R / m) ^ 2 * ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) +
        (R / m) ^ 2 * ∑ x ∈ B, ∑ a ∈ S, W96 (y x - y a) ≤
      R + R ^ 2 * W96 0 / m ^ 2 * (D + 2 * V + S.card) := by
  sorry

/-- **W5.** Lemma 4, the two-tent bound (9), for uniform weights `w` on atoms in `[0, n/12]`.
Proof: rounding to the mesh `1/12` (W5a), the charge inequality (10) (W5b) and its integer
certificate with cut stretching (W5c–W5e). -/
theorem two_tent (n : ℕ) (hn : 150 ≤ n) (S : Finset ℕ) (y : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Icc (0 : ℝ) (n / 12)) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (n / 12)) :
    2 * (S.card * w) - n / 12 + 2 + 1 / 50 ≤
      w ^ 2 * ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) + 25 / 2 * w * ∑ a ∈ S, W96 (z - y a) := by
  sorry

/-- **W6.** The finite error (12) and the packing side condition at `25/2 ≤ R ≤ 1000`. -/
theorem width_error_96 {m R : ℝ} (hm : (2 : ℝ) ^ 512 ≤ m) (hR0 : 25 / 2 ≤ R) (hR1 : R ≤ 1000) :
    W96 0 * (3136 * m * multBound m / packScale m ^ 2 +
        14 * R * level96 / m * (1 + 300 * multBound m + 8 * packScale m) +
        R ^ 2 / m ^ 2 * (48 * progBound m + 100 * quadBound m + 2 * repBound m + width * m)) <
      4 / 10000 ∧
    2 * (14 * m) * multBound m ≤ packScale m ^ 2 ∧ 1 ≤ packScale m := by
  sorry

open scoped Classical in
/-- **W7.** The terminal width (the corollary of §4 at the finite parameters of §5): from
W1–W6 with `S` a maximum independent set, `R = ⌈12/λ⌉/12` and `|B| = ⌈(25/2)m/R⌉`. -/
theorem graph_width_96 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    {lam : ℝ} (hlam0 : 1 / 1000 ≤ lam) (hlam1 : lam ≤ sigma)
    (hα : (1 - lam - recFrac) * Real.sqrt M ≤ (G.induce (U : Set ℕ)).indepNum) :
    (U.card : ℝ) < (G.induce (U : Set ℕ)).indepNum + 25 / 2 * lam * Real.sqrt M := by
  sorry

/- ## Stage T: the tail and the assembly -/

/-- The pair tail of the plan: the tilted bound of `IndepTail` for one leaf, times the
number of containers and leaves, is below `1/4`. -/
def PairTail96 : Prop :=
  ∀ {M : ℕ} (_hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) {α n : ℕ}
    (_hα0 : (seedSize M sigma : ℝ) - recFrac * Real.sqrt M ≤ α)
    (_hα : (α : ℝ) ≤ (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M)
    (_hsize : ∀ lam : ℝ, 1 / 1000 ≤ lam → lam ≤ sigma →
      (1 - lam - recFrac) * Real.sqrt M ≤ α → (n : ℝ) < α + 25 / 2 * lam * Real.sqrt M),
    let q := 1 - (delta : ℝ)
    let A := 1 - q + q * tilt
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
    Real.exp (coverLog M sigma + refineRate * Real.sqrt M) *
      (tilt ^ (-((seedSize M sigma : ℝ) - recFrac * Real.sqrt M)) *
        (A ^ 2 / B) ^ α * (B / A) ^ n) < 1 / 4

/-- **T1.** The pair tail (numerics; model `Erdos530Gap75/Parameters512.lean`). -/
theorem pair_tail_96 : PairTail96 := by
  sorry

/-- **T2.** The host bounds; a copy of `Erdos530Gap75.host75_bounds`. -/
theorem host96_bounds (N : ℕ) (hN : 2 ^ 1024 ≤ N) :
    let M := host96 N
    N ≤ M ∧ M ≤ 2 * N ∧ (2 : ℝ) ^ 512 ≤ Real.sqrt M ∧
      (1 - sigma) * Real.sqrt M < (24 / 25 : ℝ) * Real.sqrt N ∧
      (delta : ℝ) * M + (eta / 2) * N ≤ (M : ℝ) - N := by
  sorry

/-- **T3.** The short event; a copy of `Erdos530Gap75.short_probability_75`. -/
theorem short_probability_96 (N : ℕ) (hN : 2 ^ 1024 ≤ N) :
    let M := host96 N
    (deletionLaw (host M) delta).real {ω | (host M \ deleted (host M) ω).card < N} < 1 / 4 := by
  sorry

/-- **T4.** The large event: the union over `cover96` and its leaves (B1–B4, W7), with the
leaves of `α(G[U]) < seedSize − f·m` contributing nothing (an induced subgraph has no larger
independence number), and the rest bounded by `IndepTail` and `PairTail96`. The model is
`Erdos530Gap75.large_sidon_probability_of_cover`. -/
theorem large_sidon_probability_96 (hcover : Cover96) (htail : IndepTail)
    (hpair : PairTail96) {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M sigma)} < 1 / 4 := by
  sorry

/-- **T5.** Step 7: a copy of `Erdos530Gap75.visible_gap_75_of_large` with T2, T3. -/
theorem visible_gap_96_of_large (N : ℕ) (hN : 2 ^ 1024 ≤ N)
    (hlarge : (deletionLaw (host (host96 N)) delta).real
      {ω | containsSidon (host (host96 N) \ deleted (host (host96 N)) ω)
        (seedSize (host96 N) sigma)} < 1 / 4) :
    (Erdos530FC.ell N : ℝ) < (24 / 25) * Real.sqrt N := by
  sorry

/-- **Target.** For every `N ≥ 2^1024`, `ℓ(N) < (24/25)·√N`. -/
theorem visible_gap_96 :
    ∀ N : ℕ, 2 ^ 1024 ≤ N → (Erdos530FC.ell N : ℝ) < (24 / 25) * Real.sqrt N := fun N hN =>
  visible_gap_96_of_large N hN
    (large_sidon_probability_96 cover96 indepTail_holds pair_tail_96 (host96_bounds N hN).2.2.1)

end

end ErdosSwarm.Erdos530Gap96
