import ErdosSwarm.Erdos530Gap93.RowParameters
import ErdosSwarm.Erdos530Gap94.Data
import ErdosSwarm.Erdos530Gap.Queries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared definitions for the 93/100 row of Erdős #530 at 2^332

The rules, transfer table, refinement terms and properties of `Plan.lean`, moved here
unchanged so that the lemma modules of `PLAN.md` can state their results against them.
The row constants, the kernel and the error terms are in `RowParameters.lean`.
The proof is in `experiments/erdos530/upper-slope2/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (State Query Faces advance chooseQuery active steps follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves iso)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount progCount)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

abbrev m (M : ℕ) : ℝ := Real.sqrt M
def LargeHost (M : ℕ) : Prop := (2 : ℝ) ^ 166 ≤ m M
/-- The deletion target `⌈κ m⌉`. -/
def target (M : ℕ) : ℕ := seedSize M (1 - kappa)

/- ## Lemma 6: the first container (threshold Lemma 3) -/

/-- The sampling rate `p` with `p^3 = 24576 log M / m`. -/
def sampleRate (M : ℕ) : ℝ := (24576 * Real.log M / m M) ^ (1 / 3 : ℝ)
def sampleCost (M : ℕ) : ℝ := ((⌊2 * sampleRate M * m M⌋₊ : ℝ) + 1) * Real.log M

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

/-- The rational checks (2) of slope2 §1 with `T(z,b) = z² + b(2z - (5/2)(1+ξ-z))`. -/
def groupT (z b : ℝ) : ℝ := z ^ 2 + b * (2 * z - 5 / 2 * (1 + xi - z))

/- ## Kernel, transfer table and paired rounding (slope2 §2) -/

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

def AllRows : Prop :=
  ∀ n i s : ℕ, 288 ≤ n → 8 ∣ n → 2 * i ≤ n → s ≤ n → ∃ c : Nodes n → ℝ, RowOK n i s c

/-- (5) for every nonnegative atomic measure on `[0, R]`, `R = n/240`. -/
def ContinuousLower : Prop :=
  ∀ n : ℕ, 288 ≤ n → 8 ∣ n → let R := (n : ℝ) / 240
    ∀ y ∈ Set.Icc (0 : ℝ) R, ∀ (neg : Bool) (c : ℝ),
      Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) R → ∀ (S : Finset ℕ) (z mass : ℕ → ℝ),
      (∀ j ∈ S, z j ∈ Set.Icc 0 R) → (∀ j ∈ S, 0 ≤ mass j) →
      2 * (∑ j ∈ S, mass j) - R + beta ≤
        (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
          ∑ j ∈ S, mass j * localWeight R neg c y (z j)

/- ## The first refinement and Lemma 7 (slope2 §5) -/

/-- The error `E₁` of the first refinement at `m₀ = 2^166`. -/
def firstError : ℝ :=
  let m0 : ℝ := 2 ^ 166
  let L1 : ℝ := firstLevel
  32 * capC ^ 2 / (3 * Real.sqrt m0) + 2 * capC * L1 * (601 / m0 + 6 / Real.sqrt m0) +
    96 * 18 * Real.sqrt (L1 / m0) + (400 * L1 ^ 3 + 1) / m0

def FirstLeafSize : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C I : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 193 * m M →
    I ⊆ C → IsSidon (I : Set ℕ) → target M ≤ I.card →
    let P := (follow C firstLevel I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < capA * m M

/-- Cover after the first refinement: outputs of size below `A·m`. -/
def OuterCover : Prop :=
  ∀ {M : ℕ}, LargeHost M →
    Cover M (target M) (capA * m M)
      (sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)))

/-- W. Lemma 7: every retained final leaf has width below `(1+η) m`. -/
def FiniteWidth : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ capA * m M →
    ∀ P ∈ leavesT C (Thresholds.final lastLevel),
      let a : ℝ := (P.graph.induce (P.live : Set ℕ)).indepNum
      target M ≤ P.fixed.card + a →
        a + (delta : ℝ) * ((P.live.card : ℝ) - a) < (1 + eta) * m M

/- ## Deletion, count and exact host (slope2 §6) -/

/-- Tilt and separating rate. In floating point the count of slope2's row is
5.4782e-8 with `f₁ = 18·193/L₁` (5.4634e-8 with slope2's `12·193/L₁`), and the tilt
exponent at `y = 1 + 1/1015` is 5.6730e-8 (T1–T2 verify exactly). -/
def tilt : ℝ := 1 + 1 / 1015
def rate : ℝ := 111 / 2000000000

def finalCost (M : ℕ) : ℝ := finalFrac * m M * (1 + Real.log (capA / finalFrac))

def LeafTail : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {U : Finset ℕ}, U ⊆ host M → ∀ G : SimpleGraph ℕ,
    let a : ℝ := (G.induce (U : Set ℕ)).indepNum
    a + (delta : ℝ) * ((U.card : ℝ) - a) ≤ (1 + eta) * m M →
    (deletionLaw (host M) delta).real
      {ω | (kappa - finalFrac) * m M ≤
        ((G.induce ((U \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-rate * m M)

def survivors (M : ℕ) (ω : Mask (host M)) := host M \ deleted (host M) ω

def host93 (N : ℕ) : ℕ := ⌊(N : ℝ) / q⌋₊

end

end ErdosSwarm.Erdos530Gap93
