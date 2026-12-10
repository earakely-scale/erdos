import ErdosSwarm

/-!
# Plan for the 93/100 row of Erdős #530 at 2^332

Interfaces for the proof in `experiments/erdos530/upper-slope2/NOTES.md` (§§1–6), which
uses the cover and refinements of `experiments/erdos530/upper-slope-threshold/NOTES.md`.
`PLAN.md` gives the briefs, the reused Gap94 lemmas and the certificate measurement.
This standalone module has open obligations (`sorry`); the library root does not import it.
The last proof below assembles the plan.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (State Query Faces advance chooseQuery active steps follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves iso)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount progCount)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

/- ## Row constants (slope2 §6, row b = 166) -/

def delta : unitInterval := ⟨29243 / 216000, by constructor <;> norm_num⟩
def q : ℝ := 1 - (delta : ℝ)
def eta : ℝ := 298 / 10 ^ 7
def gamma : ℝ := 141 / 10 ^ 6
def kappa : ℝ := q + gamma
def beta : ℝ := 271 / 1000
def rho : ℝ := 1 / 60
def xi : ℝ := 1 / 128
def capC : ℝ := 33 / 32
def capA : ℝ := 19 / 10
def firstLevel : ℕ := 27 * 2 ^ 43
def lastLevel : ℕ := 9 * 2 ^ 26

abbrev m (M : ℕ) : ℝ := Real.sqrt M
def LargeHost (M : ℕ) : Prop := (2 : ℝ) ^ 166 ≤ m M
/-- The deletion target `⌈κ m⌉`. -/
def target (M : ℕ) : ℕ := seedSize M (1 - kappa)


/- ## Lemma 6: the first container (threshold Lemma 3) -/

/-- The sampling rate `p` with `p^3 = 24576 log M / m`. -/
def sampleRate (M : ℕ) : ℝ := (24576 * Real.log M / m M) ^ (1 / 3 : ℝ)
def sampleCost (M : ℕ) : ℝ := ((⌊2 * sampleRate M * m M⌋₊ : ℝ) + 1) * Real.log M

/-- K1. Signed-difference count, sparse exceptional sites, disjoint triple supports and a
p-sample give containers of size `193 m` (slope2 Lemma 6). Gap94's `small_subsets_card`
counts the samples. -/
theorem sample_cover {M : ℕ} (_hm : LargeHost M) :
    Cover M (target M) (193 * m M) (sampleCost M) := by sorry

/- ## Generalized five rules (threshold Lemma 5) -/

/-- Minimum degrees for the five rules in their priority order. -/
structure Thresholds where
  vertexEdges : ℕ
  pairTriples : ℕ
  vertexTriples : ℕ
  pairActive : ℕ
  vertexActive : ℕ

/-- The accepted rules at level `l`. -/
def Thresholds.ordinary (l : ℕ) : Thresholds := ⟨l, l, l ^ 2, l ^ 2, l ^ 3⟩
/-- The thresholds of threshold Lemma 5 at level `L`. -/
def Thresholds.final (L : ℕ) : Thresholds := ⟨L, 2 * L, 8 * L ^ 2, 16 * L ^ 2, 1024 * L ^ 3⟩

noncomputable def queryT (s : State) (th : Thresholds) : Option Query :=
  [chooseQuery s s.edges 1 th.vertexEdges .removeVertices,
   chooseQuery s s.triples 2 th.pairTriples .removeVertices,
   chooseQuery s s.triples 1 th.vertexTriples .insertEdges,
   chooseQuery s (active s) 2 th.pairActive .insertEdges,
   chooseQuery s (active s) 1 th.vertexActive .insertTriples].findSome? id

noncomputable def runT (C : Finset ℕ) (th : Thresholds) (answer : ℕ → Finset ℕ → Bool) :
    ℕ → State × Finset ℕ
  | 0 => (⟨∅, C, ∅, ∅⟩, ∅)
  | i + 1 =>
    let (s, Y) := runT C th answer i
    match queryT s th with
    | none => (s, Y)
    | some qq =>
      let yes := answer i qq.face
      (advance s qq yes, if yes then insert i Y else Y)

noncomputable def followT (C : Finset ℕ) (th : Thresholds) (I : Finset ℕ) : State × Finset ℕ :=
  runT C th (fun _ f => decide (f ⊆ I)) (steps C)

def leavesT (C : Finset ℕ) (th : Thresholds) : Finset Leaf :=
  (C.powerset.filter fun I : Finset ℕ => IsSidon (I : Set ℕ)).image
    fun I => (followT C th I).1.leaf

/-- R0. The generalized run agrees with the accepted one on the ordinary thresholds. -/
theorem followT_ordinary (C I : Finset ℕ) (l : ℕ) :
    followT C (Thresholds.ordinary l) I = follow C l I := by sorry

/-- Final record fraction `f_l` of threshold Lemma 5 (4), evaluated at `l = 17/20`. -/
def finalFrac : ℝ :=
  let l : ℝ := 17 / 20
  let d := capA - l
  let e := 3 * d + l / 2
  let z := 24 * d + 8 * l / 3 + (2 + 2 / (lastLevel : ℝ)) * e
  (d + e / 8 + z / 1024) / lastLevel

/-- First-refinement record fraction `f₁ = 18·193/L₁`, that is `193 ρ` with `ρ = 18/L₁`, the
smallest density allowed by Gap103's `fixed_card_le_of_level` and `leaf_count_of_level`
(`18 ≤ ρ * L₁`). slope2's row uses `12·193/L₁`, which those lemmas do not cover. -/
def firstFrac : ℝ := 18 * 193 / firstLevel

/-- Record fraction (4) of threshold Lemma 5 for `|C| ≤ A m` and `l m ≤ |U|`. -/
def recordFrac (A l L : ℝ) : ℝ :=
  let d := A - l
  let e := 3 * d + l / 2
  let z := 24 * d + 8 * l / 3 + (2 + 2 / L) * e
  (d + e / 8 + z / 1024) / L

open ErdosSwarm.Erdos530Gap94 (RepBound Matched) in
/-- R1–R2. Threshold Lemma 5: containment, independence, the record bound (4) and the
terminal census for the final thresholds. `reps` generalizes Gap94's
`terminal_matching_card_le`, which assumes termination under the ordinary thresholds, to
termination under `Thresholds.final L`. -/
structure FinalRules : Prop where
  path {C I : Finset ℕ} {L : ℕ} (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ)) :
    let P := (followT C (Thresholds.final L) I).1.leaf
    P.fixed ⊆ I ∧ I ⊆ P.fixed ∪ P.live ∧ P.graph.IsIndepSet ((I \ P.fixed : Finset ℕ) : Set ℕ)
  record {C I : Finset ℕ} {L : ℕ} {m A l : ℝ} (hL : 1024 ≤ L) (hm : 0 < m)
      (hC : (C.card : ℝ) ≤ A * m) (hl : 0 ≤ l) (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ))
      (hu : l * m ≤ ((followT C (Thresholds.final L) I).1.live.card : ℝ)) :
    ((followT C (Thresholds.final L) I).1.fixed.card : ℝ) ≤ recordFrac A l L * m
  replay {C : Finset ℕ} {L : ℕ} {P Q : Leaf} (hP : P ∈ leavesT C (Thresholds.final L))
      (hQ : Q ∈ leavesT C (Thresholds.final L)) (h : P.fixed = Q.fixed) : P = Q
  degree {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
      (hP : P ∈ leavesT C (Thresholds.final L)) :
    ∀ v ∈ P.live, (P.live.filter (P.graph.Adj v)).card ≤ L
  reps {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
      (hP : P ∈ leavesT C (Thresholds.final L)) {S : Finset ℕ} (hS : S ⊆ P.live)
      (hind : P.graph.IsIndepSet (S : Set ℕ)) :
    RepBound S (32 * (L : ℝ) ^ 2 + 8 * L)
  quadruples {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
      (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live) :
    ((edgeFreeQuadruples P.graph X).card : ℝ) ≤ 1024 * X.card * (L : ℝ) ^ 3
  progressions {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
      (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live)
      {n₀ : ℝ} (hn : (X.card : ℝ) ≤ n₀) (h0 : 1024 * (L : ℝ) ^ 2 ≤ n₀) :
    (progCount X : ℝ) ^ 2 ≤ 39 * n₀ ^ 3 * L

theorem final_rules : FinalRules := by sorry

/-- Seed excess `V = ∑_{d>0} (r_S(d) - 1)₊`. -/
def excess (M : ℕ) (S : Finset ℕ) : ℝ := ∑ d ∈ Icc 1 M, ((diffCount S d - 1 : ℕ) : ℝ)

/-- Incidence loss (1) of threshold Lemma 4. -/
def loss4 (n : ℝ) (L : ℕ) (K J H P Q : ℝ) : ℝ :=
  2 * K ^ 2 * n ^ 2 * J / H + n * L * (1 + 300 * J + 2 * H) + 48 * P + 100 * Q

open ErdosSwarm.Erdos530Gap94 (RepBound Matched) in
/-- P4. Threshold Lemma 4: charge the incidences of multiply listed outsiders one by one.
This generalizes two Gap96 lemmas: `packed_heavy_list_of_common_hits` assumes `2 n J ≤ H²`
(here `K n J / (K - 1) ≤ H²`, so `16 n J / 15` at `K = 16`), and `Discard96.discard_core`
assumes a unique listed map at every outsider with a `4 n L H` light-map term (here a map
chosen per incidence and `2 n L H`). -/
def IncidencePacking : Prop :=
  ∀ {U S B : Finset ℕ} {G : SimpleGraph ℕ} {L : ℕ} {K J H : ℝ},
    S ⊆ U → G.IsIndepSet (S : Set ℕ) → B ⊆ U \ S → RepBound S J →
    (∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) → 1 < K → 1 ≤ H →
    K * B.card * J / (K - 1) ≤ H ^ 2 →
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S B A g ∧
      (((B ×ˢ S) \ A).card : ℝ) ≤
        loss4 B.card L K J H (progCount U) (edgeFreeQuadruples G U).card

theorem incidence_packing : IncidencePacking := by sorry

/-- The group `B_t` of slope2 Lemma 2: outsiders assigned the isometry `t` whose image lies
in the seed. `Matched` constrains `g` only at partnered outsiders, and those satisfy
`iso (g u) u ∈ S`, so the filter drops only outsiders without a map. -/
def group (S B : Finset ℕ) (g : ℕ → Bool × ℤ) (t : Bool × ℤ) : Finset ℕ :=
  B.filter fun u => g u = t ∧ ∃ a ∈ S, iso t (u : ℤ) = (a : ℤ)

open ErdosSwarm.Erdos530Gap94 (Matched) in
/-- G2. slope2 Lemma 2: a group of outsiders sharing one isometry, and the distance count
with groups of size at most `H`. -/
def GroupWindow : Prop :=
  ∀ {M : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}, 0 < M →
    S ⊆ host M → B ⊆ host M → Disjoint B S → Matched S B A g →
    let E : ℝ := S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card
    (∀ t : Bool × ℤ, ∀ θ : ℝ, 0 < θ →
      ((S.card : ℝ) + (Real.sqrt 2 - 1) * (group S B g t).card) ^ 2 ≤
        (1 + θ) * M * (1 + E / (θ * M))) ∧
    ∀ H : ℝ, (∀ t : Bool × ℤ, ((group S B g t).card : ℝ) ≤ H) →
      (S.card : ℝ) ^ 2 + B.card * (2 * S.card - H) ≤ 2 * M + E

theorem group_window : GroupWindow := by sorry

/-- The rational checks (2) of slope2 §1 with `T(z,b) = z² + b(2z - (5/2)(1+ξ-z))`. -/
def groupT (z b : ℝ) : ℝ := z ^ 2 + b * (2 * z - 5 / 2 * (1 + xi - z))

/-- G2′. The exclusions (2). The second one only needs both endpoints `b = 5/6, 1`. -/
theorem group_exclusion :
    2 + xi ^ 2 < groupT (43 / 50) 1 ∧
      ∀ b ∈ Set.Icc (5 / 6 : ℝ) 1, 2 + xi ^ 2 < groupT (1 - (delta : ℝ) * b) b := by sorry

/- ## Kernel, transfer table and paired rounding (slope2 §2) -/

/-- The five broad tents `(k, w)` of the kernel. -/
def tents : List (ℕ × ℕ) := [(42, 54), (108, 99), (132, 89), (156, 332), (192, 163)]

/-- Broad part of `K_r`: `∑ w (k - |r|)₊ / (1024 k²)`. -/
def broad (r : ℕ) : ℝ := (tents.map fun kw => (kw.2 * (kw.1 - r) : ℕ) / (1024 * (kw.1 : ℝ) ^ 2)).sum

/-- The integer-displacement kernel `K_r = (287/1024)·[r = 0] + broad r`. -/
def K (r : ℕ) : ℝ := (if r = 0 then 287 / 1024 else 0) + broad r

/-- `W(r/240) = 240 K_r`, interpolated linearly. -/
def W (z : ℝ) : ℝ :=
  let r := |240 * z|
  240 * ((1 - Int.fract r) * K ⌊r⌋₊ + Int.fract r * K (⌊r⌋₊ + 1))

/-- The radius and depth knots and the integer amounts of the transfer table. -/
def radKnots : List ℕ := [0, 42, 78, 108, 132, 156, 192]
def amounts : List (List ℕ) :=
  [[2477, 2477, 1310, 1159, 591, 591, 245, 0], [3111, 848, 848, 357, 196, 94, 94, 0],
   [2015, 348, 185, 185, 185, 0, 0, 0], [1103, 614, 176, 176, 176, 109, 0, 0],
   [569, 569, 569, 563, 337, 140, 0, 0], [152, 152, 152, 152, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0]]
def amount (row col : ℕ) : ℕ := (amounts.getD row []).getD col 0

/-- `⌊4096 · 240 · broad r⌋`, the clip of the transfer table. -/
def payCap (r : ℕ) : ℕ :=
  ⌊(tents.map fun kw => ((960 * kw.2 * (kw.1 - r) : ℕ) : ℚ) / (kw.1 : ℚ) ^ 2).sum⌋₊

/-- `PAY[r][t]` of `certificate.py` in units `1/4096`: bilinear interpolation between the
knots, depth clipped at 135, rounded with ties upward, clipped to `payCap r`. -/
def payNum (r t : ℕ) : ℕ :=
  if 192 ≤ r then 0 else
    let row := radKnots.findIdx (r < ·) - 1
    let low := radKnots.getD row 0
    let high := radKnots.getD (row + 1) 192
    let d := min t 135
    let left := d * 7 / 135
    let rem := d * 7 % 135
    let a (c : ℕ) := (high - r) * amount row c + (r - low) * amount (row + 1) c
    min (((135 - rem) * a left + rem * a (min (left + 1) 7) + 135 * (high - low) / 2) /
      (135 * (high - low))) (payCap r)

/-- The transfer amount `P(r,t)`. -/
def pay (r t : ℕ) : ℝ := (payNum r t : ℝ) / 4096

/-- Endpoint distance `e_n(j)` of a node inside `[0,n]`. -/
def depthAt (n : ℕ) (j : ℤ) : ℕ := min j.toNat (n - j.toNat)

/-- The rounding `Q_v(z) = ⌊240 z + v⌋` and the image phase `v' = {εv - 240c}`. -/
def node (v z : ℝ) : ℤ := ⌊240 * z + v⌋
def imagePhase (neg : Bool) (c v : ℝ) : ℝ := Int.fract ((if neg then -v else v) - 240 * c)

/-- The incidence weight (3) at phase `v`, for outsider `y`, seed point `z` and map
`z ↦ ±z + c`, on the interval of `n = ⌊240 R⌋` nodes. -/
def phaseWeight (R : ℝ) (neg : Bool) (c v y z : ℝ) : ℝ :=
  let n := ⌊240 * R⌋₊
  let i := node v y
  let r := (node v z - i).natAbs
  let gj := node (imagePhase neg c v) (Erdos530Gap103.isoR neg c z)
  if 0 ≤ gj ∧ gj ≤ n then 240 * K r + pay r (depthAt n i) - pay r (depthAt n gj)
  else 2 * 240 * K r

/-- Its phase average `L_{y,g}(z)`. -/
def localWeight (R : ℝ) (neg : Bool) (c y z : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, phaseWeight R neg c v y z

/-- The real translation of the integer isometry `t` in the coordinates `point M R`. -/
def mapShift (M : ℕ) (R : ℝ) (t : Bool × ℤ) : ℝ :=
  if t.1 then R * ((t.2 : ℝ) - 1) / M else R * (t.2 : ℝ) / M

open ErdosSwarm.Erdos530Gap94 (point) in
/-- The left side of (4): the seed energy plus the averaged local weights. -/
def budgetLHS (M : ℕ) (R : ℝ) (S B : Finset ℕ) (g : ℕ → Bool × ℤ) : ℝ :=
  (R / m M) ^ 2 * ((∑ a ∈ S, ∑ b ∈ S, W (point M R a - point M R b)) +
    ∑ u ∈ B, ∑ a ∈ S, localWeight R (g u).1 (mapShift M R (g u)) (point M R u) (point M R a))

open ErdosSwarm.Erdos530Gap94 (Matched) in
/-- E1′. slope2 Lemma 3: each good distance spends at most twice its kernel weight, since
the paired phases exchange the two transfers in (3). Only at the certified grid radii
`R = n/240` (those of `ContinuousLower`, the only ones W uses): off the grid the node range
`[0, ⌊240R⌋]` breaks the pairing. cx-brisk-tern's counterexample (27059): `M = 4`,
`R = 1/480`, `S = {1,2}`, incidences `(3,1), (4,2)` under `g x = 5 - x` give paired average
121.47 against `2W = 103.64`. `⌊240R⌋ ≥ 288` alone is not enough either (cx-north-wren, 27073):
`M = 2311`, `R = 2311/1920` (so `⌊240R⌋ = 288`), `S = {2310}`, `B = [1,2311] \ S`, `A = B ×ˢ S`,
`g_u z = z + 2310 - u` give cross weight 1933.04… against `M/R = 1920`, because a host point
can round to node 289. Hence `R = n/240` exactly. -/
def TransferBudget : Prop :=
  ∀ {M n : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ},
    0 < M → 288 ≤ n → 8 ∣ n → let R := (n : ℝ) / 240
    S ⊆ host M → B ⊆ host M → Disjoint B S → Matched S B A g →
    budgetLHS M R S B g ≤
      R + W 0 * R ^ 2 * (S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) / M

theorem transfer_budget : TransferBudget := by sorry

/- ## The integer energy certificate (slope2 Lemma 4) -/

abbrev Nodes (n : ℕ) := Fin (n + 1)

/-- The local row after normalizing the image to `j ↦ s + j - i`. -/
def localRow (n i s : ℕ) (j : Nodes n) : ℝ :=
  let r := Nat.dist j.val i
  let img : ℤ := (s : ℤ) + j.val - i
  if 0 ≤ img ∧ img ≤ n then 240 * K r + pay r (min i (n - i)) - pay r (depthAt n img)
  else 2 * 240 * K r

/-- The parenthesis of (6) for trial charges `c`, with `T = K - (287/1024) I`. -/
def rowCost (n i s : ℕ) (c : Nodes n → ℝ) : ℝ :=
  let Tc (j : Nodes n) := ∑ k, broad (Nat.dist j.val k.val) * c k
  (∑ j, c j * Tc j) + 1024 / 287 * ∑ j, (max 0 (1 - localRow n i s j / 2 - Tc j)) ^ 2

def RowOK (n i s : ℕ) (c : Nodes n → ℝ) : Prop := rowCost n i s c ≤ n - 240 * beta

/-- Unit charges on `192` nodes around a cut, at distance at least `384` from the center. -/
def Shoulder {n : ℕ} (i cut : ℕ) (c : Nodes n → ℝ) : Prop :=
  384 ≤ Nat.dist cut i ∧ ∀ j : Nodes n, Nat.dist j.val cut ≤ 192 → c j = 1

/-- Arms `a ≤ b ≤ 768`: every image center on the progression, and the capped arms at
their own length with a cut halfway along each capped arm. -/
def BaseRows : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ 768 → 288 ≤ a + b → (8 ∣ a + b ∨ b = 768) → ∀ s ≤ a + b,
    ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
      (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c)

/-- The rows `certificate.py` checks: image centers `s ≤ 327` or `s > n - 327`, where
`327 = 192 + 135` is its `reach`. For `n ≤ 654` this is every `s`. -/
def EdgeRows : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ 768 → 288 ≤ a + b → (8 ∣ a + b ∨ b = 768) → ∀ s ≤ a + b,
    (s ≤ 327 ∨ a + b < s + 327) →
    ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
      (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c)

/-- G1a′–G1c′. The packed Lean decoder, its soundness to the integer form of (6) with
`p_j ≤ 2^16 (Tc)_j < p_j + 5`, and the sharded replay of the 516,096 shift intervals. -/
theorem edge_rows : EdgeRows := by sorry

theorem K_eq_zero {r : ℕ} (hr : 192 ≤ r) : K r = 0 := by
  have h0 : r ≠ 0 := by omega
  have h1 : 42 - r = 0 := by omega
  have h2 : 108 - r = 0 := by omega
  have h3 : 132 - r = 0 := by omega
  have h4 : 156 - r = 0 := by omega
  have h5 : 192 - r = 0 := by omega
  simp [K, broad, tents, h0, h1, h2, h3, h4, h5]

theorem pay_eq_zero {r : ℕ} (hr : 192 ≤ r) (t : ℕ) : pay r t = 0 := by
  simp [pay, payNum, hr]

/-- The transfer table only reads the depth through `min t 135`. -/
theorem pay_deep {r t : ℕ} (ht : 135 ≤ t) : pay r t = pay r 135 := by
  simp [pay, payNum, min_eq_right ht]

/-- G1c′ coverage. The kernel and the table vanish from radius `192`, and the depth is
clipped at `135`, so a local row does not depend on an image center `327 ≤ s ≤ n - 327`. -/
theorem localRow_deep {n i s : ℕ} (hs : 327 ≤ s) (hsn : s + 327 ≤ n) (j : Nodes n) :
    localRow n i s j = if Nat.dist j.val i < 192 then
      240 * K (Nat.dist j.val i) + pay (Nat.dist j.val i) (min i (n - i)) -
        pay (Nat.dist j.val i) 135 else 0 := by
  have hj := j.isLt
  have hdist : Nat.dist j.val i = j.val - i + (i - j.val) := rfl
  unfold localRow
  dsimp only
  split_ifs with himg hr hr
  · congr 1
    apply pay_deep
    simp only [depthAt]
    omega
  · simp [K_eq_zero (not_lt.mp hr), pay_eq_zero (not_lt.mp hr)]
  · exfalso
    exact himg ⟨by omega, by omega⟩
  · simp [K_eq_zero (not_lt.mp hr)]

theorem localRow_interior {n i s : ℕ} (hs : 327 ≤ s) (hsn : s + 327 ≤ n) :
    localRow n i s = localRow n i 327 := by
  funext j
  rw [localRow_deep hs hsn, localRow_deep le_rfl (by omega)]

/-- G1c′ coverage: the interior image centers share the row of `s = 327`. -/
theorem base_rows_of_edges (h : EdgeRows) : BaseRows := by
  intro a b hab hb hn h8 s hs
  by_cases he : s ≤ 327 ∨ a + b < s + 327
  · exact h a b hab hb hn h8 s hs he
  · simp only [not_or, not_le, not_lt] at he
    obtain ⟨c, hc, h1, h2⟩ := h a b hab hb hn h8 327 (by omega) (Or.inl le_rfl)
    refine ⟨c, ?_, h1, h2⟩
    unfold RowOK rowCost at hc ⊢
    rwa [localRow_interior he.1.le he.2]

theorem base_rows : BaseRows := base_rows_of_edges edge_rows

def AllRows : Prop :=
  ∀ n i s : ℕ, 288 ≤ n → 8 ∣ n → 2 * i ≤ n → s ≤ n → ∃ c : Nodes n → ℝ, RowOK n i s c

/-- G3′. Stretch both capped arms: inserted unit charges add exactly 1 to the cost, and
image centers deeper than `192 + 135` share the interior representative. -/
theorem stretch_rows (_hb : BaseRows) : AllRows := by sorry

/-- (5) for every nonnegative atomic measure on `[0, R]`, `R = n/240`. -/
def ContinuousLower : Prop :=
  ∀ n : ℕ, 288 ≤ n → 8 ∣ n → let R := (n : ℝ) / 240
    ∀ y ∈ Set.Icc (0 : ℝ) R, ∀ (neg : Bool) (c : ℝ),
      Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) R → ∀ (S : Finset ℕ) (z mass : ℕ → ℝ),
      (∀ j ∈ S, z j ∈ Set.Icc 0 R) → (∀ j ∈ S, 0 ≤ mass j) →
      2 * (∑ j ∈ S, mass j) - R + beta ≤
        (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
          ∑ j ∈ S, mass j * localWeight R neg c y (z j)

/-- G4′–G5′. Expand `(z-c)ᵀT(z-c) ≥ 0` (the broad tents count common windows), minimize
the scalar squares, and average the source phase with the image phase `v'`. -/
theorem continuous_lower (_hr : AllRows) : ContinuousLower := by sorry

/- ## The first refinement and Lemma 7 (slope2 §5) -/

/-- The error `E₁` of the first refinement at `m₀ = 2^166`. -/
def firstError : ℝ :=
  let m0 : ℝ := 2 ^ 166
  let L1 : ℝ := firstLevel
  32 * capC ^ 2 / (3 * Real.sqrt m0) + 2 * capC * L1 * (601 / m0 + 6 / Real.sqrt m0) +
    96 * 18 * Real.sqrt (L1 / m0) + (400 * L1 ^ 3 + 1) / m0

/-- C0. `E₁ < ξ²`, `L₁² ≤ 2 m₀` and `κ - f₁ ≥ 43/50`. -/
theorem first_error :
    firstError < xi ^ 2 ∧ (firstLevel : ℝ) ^ 2 ≤ 2 * 2 ^ 166 ∧ 43 / 50 ≤ kappa - firstFrac := by
  sorry

def FirstLeafSize : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C I : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 193 * m M →
    I ⊆ C → IsSidon (I : Set ℕ) → target M ≤ I.card →
    let P := (follow C firstLevel I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < capA * m M

/-- C1. Ordinary rules at `L₁` (Gap103 record `18·193/L₁`, `Q₄ ≤ 2mL₁³`,
`P₃ ≤ 18 m^{3/2} √L₁`, seed `J = 2`, `V = 0`), packing with `K₀ = 2`, `H = 3√m`, then the
first exclusion of (2) for `⌈m⌉` outsiders. -/
theorem first_leaf_size (_hp : IncidencePacking) (_hg : GroupWindow)
    (_hx : type_of% @group_exclusion) (_he : type_of% @first_error) : FirstLeafSize := by sorry

/-- Cover after the first refinement: outputs of size below `A·m`. -/
def OuterCover : Prop :=
  ∀ {M : ℕ}, LargeHost M →
    Cover M (target M) (capA * m M)
      (sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)))

/-- C2. Union of the narrow first-refinement outputs over the sample containers; the
leaf count is Gap103's `leaf_count_of_level`. -/
theorem outer_cover_of_parts (_hs : type_of% @sample_cover) (_hf : FirstLeafSize) :
    OuterCover := by sorry

/-- W. Lemma 7: every retained final leaf has width below `(1+η) m`. -/
def FiniteWidth : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ capA * m M →
    ∀ P ∈ leavesT C (Thresholds.final lastLevel),
      let a : ℝ := (P.graph.induce (P.live : Set ℕ)).indepNum
      target M ≤ P.fixed.card + a →
        a + (delta : ℝ) * ((P.live.card : ℝ) - a) < (1 + eta) * m M

/-- The error terms (7) at `m₀ = 2^166` and the certified radius range. -/
def capJ : ℝ := 32 * (lastLevel : ℝ) ^ 2 + 8 * lastLevel
def errU0 : ℝ := (1024 * capC ^ 2 * capJ / (6 * lastLevel) + 24 * capC * (lastLevel : ℝ) ^ 2) /
  Real.sqrt (2 ^ 166)
def errU1 : ℝ := 2 * capC * lastLevel * (1 + 300 * capJ) / 2 ^ 166
def errU2 : ℝ := 96 * 17 * Real.sqrt (lastLevel / 2 ^ 166) +
  (208 * 1024 * capA * (lastLevel : ℝ) ^ 3 + capC) / 2 ^ 166
def maxRadius : ℝ := 2 * (delta : ℝ) / eta + rho

/-- W0′. The numerical row of Lemma 7: `ω ≤ η²/4`, `U₀+U₁+U₂ < ξ²`, the grid inequality
with `R_min = 6/5`, `κ - f ≥ q + η`, and the side conditions `128 R_* ≤ m₀`,
`1024 L² ≤ A m₀`, `1 + ρ + ξ < C`. -/
theorem width_row :
    capA * (1 + 8 * 1024 * (lastLevel : ℝ) ^ 3) / 2 ^ 166 ≤ eta ^ 2 / 4 ∧
    errU0 + errU1 + errU2 < xi ^ 2 ∧
    W 0 * (errU0 / Real.sqrt (6 / 5) + errU1 + errU2 * maxRadius) < 2 * (1 - rho) * eta ∧
    q + eta ≤ kappa - finalFrac ∧ 128 * maxRadius ≤ 2 ^ 166 ∧
    1024 * (lastLevel : ℝ) ^ 2 ≤ capA * 2 ^ 166 ∧ 1 + rho + xi < capC := by sorry

/-- W. Lemma 7 from the window inequality, the final rules, the incidence packing with
`K₀ = 16`, `H = 6L√(m/R)`, the exclusion (2) at `R = 1`, and for `b'' < 5/6` the budget (4)
against the lower bound (5) at the certified radius nearest `1/b''`. -/
theorem width_of_bounds (_hr : FinalRules) (_hp : IncidencePacking) (_hg : GroupWindow)
    (_hx : type_of% @group_exclusion) (_ht : TransferBudget) (_hc : ContinuousLower)
    (_hw : type_of% @width_row) : FiniteWidth := by sorry

/- ## Deletion, count and exact host (slope2 §6) -/

/-- Tilt and separating rate. In floating point the count of slope2's row is
5.4782e-8 with `f₁ = 18·193/L₁` (5.4634e-8 with slope2's `12·193/L₁`), and the tilt
exponent at `y = 1 + 1/1015` is 5.6730e-8 (T1–T2 verify exactly). -/
def tilt : ℝ := 1 + 1 / 1015
def rate : ℝ := 111 / 2000000000

def finalCost (M : ℕ) : ℝ := finalFrac * m M * (1 + Real.log (capA / finalFrac))

/-- T1. Both record counts, the cover and the factor `M+1` stay below the rate. -/
theorem count_rate {M : ℕ} (_hm : LargeHost M) :
    sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)) + finalCost M +
      Real.log ((M : ℝ) + 1) < rate * m M := by sorry

def LeafTail : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {U : Finset ℕ}, U ⊆ host M → ∀ G : SimpleGraph ℕ,
    let a : ℝ := (G.induce (U : Set ℕ)).indepNum
    a + (delta : ℝ) * ((U.card : ℝ) - a) ≤ (1 + eta) * m M →
    (deletionLaw (host M) delta).real
      {ω | (kappa - finalFrac) * m M ≤
        ((G.induce ((U \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-rate * m M)

/-- T2. The tilt exponent exceeds the rate, using Gap78's logarithm enclosures. -/
theorem tilt_rate :
    rate ≤ (kappa - finalFrac) * Real.log tilt - (1 + eta) * Real.log (1 + q * (tilt - 1)) := by
  sorry

/-- T3. The accepted graph tail at the rational tilt. -/
theorem leaf_tail (_h : Erdos530Gap78.IndepTail) (_ht : type_of% @tilt_rate) :
    LeafTail := by sorry

def survivors (M : ℕ) (ω : Mask (host M)) := host M \ deleted (host M) ω

/-- T4. Union bound over the outer cover and the final leaves. Counting the retained
final leaves uses the final path containment, record bounds and replay of `FinalRules`. -/
theorem large_event (_ho : OuterCover) (_hr : FinalRules) (_hw : FiniteWidth) (_ht : LeafTail)
    (_hc : type_of% @count_rate) {M : ℕ} (_hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by sorry

def host93 (N : ℕ) : ℕ := ⌊(N : ℝ) / q⌋₊

/-- H1. Gap94's `exact_size_mass` with this `δ`; its proof only uses `0 < q < 1`. -/
theorem exact_size_mass (N : ℕ) :
    let M := host93 N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) delta).real {ω | (survivors M ω).card = N} := by
  sorry

/-- H2. Floor and coefficient inequalities for the exact-size host. -/
theorem host_bounds (N : ℕ) (hN : 2 ^ 332 ≤ N) :
    let M := host93 N
    LargeHost M ∧ M ≤ 2 * N ∧ kappa * m M ≤ (93 / 100 : ℝ) * Real.sqrt N := by
  let M := host93 N
  have hq : 0 < q := by norm_num [q, delta]
  have hNM : N ≤ M := Nat.le_floor <| (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg N) (by norm_num [q, delta]))
  have hfloor : (M : ℝ) * q ≤ N := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
  have hN' : (2 : ℝ) ^ 332 ≤ N := by exact_mod_cast hN
  refine ⟨Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hN'.trans (by exact_mod_cast hNM)),
    ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ q by norm_num [q, delta])
        (Nat.cast_nonneg (α := ℝ) M)
    exact_mod_cast (show (M : ℝ) ≤ 2 * N by linarith only [hh, hfloor])
  · apply (sq_le_sq₀ (mul_nonneg (by norm_num [kappa, gamma, q, delta]) (Real.sqrt_nonneg M))
      (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg N)]
    have hk : kappa ^ 2 ≤ (93 / 100 : ℝ) ^ 2 * q := by norm_num [kappa, gamma, q, delta]
    calc kappa ^ 2 * M ≤ ((93 / 100 : ℝ) ^ 2 * q) * M :=
           mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
         _ = (93 / 100 : ℝ) ^ 2 * (M * q) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (by positivity)

/-- H3. The strict comparison of the two events gives a host of exactly N points. -/
theorem host_of_events (N : ℕ) (hN : 2 ^ 332 ≤ N)
    (hbad : (deletionLaw (host (host93 N)) delta).real
      {ω | containsSidon (survivors (host93 N) ω) (target (host93 N))} <
        1 / ((host93 N : ℝ) + 1)) (hmass : type_of% @exact_size_mass) :
    ∃ B ⊆ host (2 * N), B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (93 / 100 : ℝ) * Real.sqrt N := by
  let M := host93 N
  let μ := deletionLaw (host M) delta
  have hex : ∃ ω, (survivors M ω).card = N ∧ ¬containsSidon (survivors M ω) (target M) := by
    by_contra! h
    have hsub : {ω | (survivors M ω).card = N} ⊆
        {ω | containsSidon (survivors M ω) (target M)} := fun _ hω => h _ hω
    exact (not_le_of_gt hbad) ((hmass N).trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨_, hMN, hk⟩ := host_bounds N hN
  exact trim_survivors (A := survivors M ω) sdiff_subset hcard.ge hMN habs (by simpa using hk)

theorem outer_cover : OuterCover :=
  outer_cover_of_parts @sample_cover
    (first_leaf_size incidence_packing group_window group_exclusion first_error)

theorem finite_width : FiniteWidth :=
  width_of_bounds final_rules incidence_packing group_window group_exclusion transfer_budget
    (continuous_lower (stretch_rows base_rows)) width_row

/-- Assembly of the proposed bound. -/
theorem visible_gap_93 :
    ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N := by
  intro N hN
  have ht : LeafTail := leaf_tail Erdos530Gap78.indepTail_holds tilt_rate
  obtain ⟨B, _, hB, hs⟩ := host_of_events N hN
    (large_event outer_cover final_rules finite_width ht @count_rate (host_bounds N hN).1)
    exact_size_mass
  exact ell_lt_of_host hB hs

end

end ErdosSwarm.Erdos530Gap93
