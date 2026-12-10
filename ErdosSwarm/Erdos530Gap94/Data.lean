import ErdosSwarm.Erdos530Gap103.Data
import ErdosSwarm.Erdos530Gap96.Data
import Mathlib.Data.Nat.Dist

/-!
# Shared definitions for the 47/50 upper bound in Erdős #530

The finite row and its covering, endpoint, grid and deletion parameters are
specified in `experiments/erdos530/upper-slope/NOTES.md` and `PLAN.md`.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples leaves iso)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount progCount tent)
open scoped Classical

noncomputable section

def delta : unitInterval := ⟨31099 / 256000, by constructor <;> norm_num⟩
def q : ℝ := 1 - (delta : ℝ)
def eta : ℝ := 1 / 1600
def kappa : ℝ := q + 1 / 400
def beta : ℝ := 243 / 1000
def rho : ℝ := 1 / 160
def tilt : ℝ := 56 / 55
def rate : ℝ := 1 / 60000

abbrev m (M : ℕ) : ℝ := Real.sqrt M
def w (M : ℕ) : ℝ := (m M) ^ (1 / 16 : ℝ)
def LargeHost (M : ℕ) : Prop := (2 : ℝ) ^ 224 ≤ m M
def firstSize (M : ℕ) : ℕ := ⌈w M ^ 14⌉₊
def outerSize (M : ℕ) : ℕ := ⌈(4 / 5 : ℝ) * m M⌉₊
def target (M : ℕ) : ℕ := seedSize M (1 - kappa)
def level (u : ℝ) : ℕ := ⌈3 * u / 2⌉₊
def firstLevel (M : ℕ) : ℕ := level (w M ^ 4)
def lastLevel (M : ℕ) : ℕ := level (w M ^ 2)
def recFrac (M : ℕ) : ℝ := 48 / w M ^ 2
def firstCost (M : ℕ) : ℝ :=
  2 * w M ^ 14 * (1 + 9 / 8 * Real.log (m M)) +
    (2 + 4 * w M ^ 4 * Real.log M) * Real.log M
def outerCost (M : ℕ) : ℝ :=
  firstCost M + (72 * m M / w M ^ 2) * (1 + Real.log (m M) / 4)
def finalCost (M : ℕ) : ℝ := recFrac M * m M * (1 + Real.log (m M) / 8)

/-- Express all fractional powers of the host size as integer powers of w. -/
theorem scale_facts {M : ℕ} (hm : LargeHost M) : (2 : ℝ) ^ 14 ≤ w M ∧ w M ^ 16 = m M := by
  have hw : w M ^ 16 = m M := by
    rw [w, ← Real.rpow_mul_natCast (Real.sqrt_nonneg _)]
    norm_num
  refine ⟨?_, hw⟩
  apply le_of_pow_le_pow_left₀ (n := 16) (by decide) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  change ((2 : ℝ) ^ 14) ^ 16 ≤ w M ^ 16
  rw [hw, ← pow_mul]
  exact hm

/-- Inputs and outputs of the two successive outer covering steps. -/
def Cover (M k : ℕ) (cap cost : ℝ) : Prop :=
  ∃ family : Finset (Finset ℕ), (family.card : ℝ) ≤ Real.exp cost ∧
    (∀ C ∈ family, C ⊆ host M ∧ (C.card : ℝ) ≤ cap) ∧
    ∀ I ⊆ host M, IsSidon (I : Set ℕ) → k ≤ I.card → ∃ C ∈ family, I ⊆ C

/- ## Seed difference graph and first containers -/

def seedGraph (T : Finset ℕ) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ 0 < diffCount T (Nat.dist x y)
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [Nat.dist_comm y x] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- S1. A seed and the remaining points of a Sidon target cannot share a gap.
The second inequality counts the diagonal and ordered edges in the collision sum. -/
structure SeedFacts : Prop where
  independent {T I : Finset ℕ} (hT : T ⊆ I) (hI : IsSidon (I : Set ℕ)) :
    (seedGraph T).IsIndepSet ((I \ T : Finset ℕ) : Set ℕ)
  collisions {M : ℕ} {T U : Finset ℕ} (hT : T ⊆ host M) (hs : IsSidon (T : Set ℕ))
      (hU : U ⊆ host M \ T) :
    (T.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 ≤
      2 * M * ((T.card : ℝ) * U.card + (adjacentPairs (seedGraph T) U).card)

/- ## Five-rule leaves and packing with the partner map retained -/

def RepBound (S : Finset ℕ) (J : ℝ) : Prop :=
  (∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) ∧ ∀ j, (sumCount S j : ℝ) ≤ J

/-- F2. The thresholds on matched pairs use the terminal state of the actual
five-rule run. Its global quadruple count alone would give a weaker bound. -/
def LocalReps : Prop :=
  ∀ {C : Finset ℕ} {L : ℕ}, 12 ≤ L → ∀ P ∈ leaves C L, ∀ S ⊆ P.live,
    P.graph.IsIndepSet (S : Set ℕ) → RepBound S (3 * (L : ℝ) ^ 2)

/-- F3. Census on the entire live set. The ambient cap may be larger than the
actual number of vertices. This allows a small or empty input container. -/
def Census : Prop :=
  ∀ {M L : ℕ} {C : Finset ℕ} {cap : ℝ}, C ⊆ host M → (C.card : ℝ) ≤ cap →
    12 ≤ L → 16 * (L : ℝ) ^ 2 ≤ cap → ∀ P ∈ leaves C L,
      P.fixed ∪ P.live ⊆ C ∧ (∀ x ∈ P.live, (P.live.filter (P.graph.Adj x)).card ≤ L) ∧
      ((edgeFreeQuadruples P.graph P.live).card : ℝ) ≤ cap * (L : ℝ) ^ 3 ∧
      (progCount P.live : ℝ) ^ 2 ≤ 39 * cap ^ 3 * L

/-- Distances avoid the seed, and every other incidence at a given distance
is the particular partner prescribed by the outsider's isometry. -/
def Matched (S B : Finset ℕ) (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ) : Prop :=
  A ⊆ B ×ˢ S ∧
    (∀ p ∈ A, ∀ a ∈ S, ∀ b ∈ S, ((a : ℤ) - b).natAbs ≠ ((p.1 : ℤ) - p.2).natAbs) ∧
    ∀ p ∈ A, ∀ r ∈ A, p ≠ r → ((p.1 : ℤ) - p.2).natAbs = ((r.1 : ℤ) - r.2).natAbs →
      (r.1 : ℤ) = iso (g p.1) p.2 ∧ (r.2 : ℤ) = iso (g p.1) p.1

def loss (B S : Finset ℕ) (L : ℕ) (J H P Q : ℝ) : ℝ :=
  8 * (B.card : ℝ) ^ 2 * J * S.card / H ^ 2 +
    B.card * (L : ℝ) * (1 + 300 * J + 8 * H) + 48 * P + 100 * Q

def MappedPacking : Prop :=
  ∀ {U S B : Finset ℕ} {G : SimpleGraph ℕ} {L : ℕ} {J H : ℝ},
    S ⊆ U → G.IsIndepSet (S : Set ℕ) → B ⊆ U \ S → RepBound S J →
    (∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) → 1 ≤ H → 2 * (B.card : ℝ) * J ≤ H ^ 2 →
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S B A g ∧
      (((B ×ˢ S) \ A).card : ℝ) ≤ loss B S L J H (progCount U) (edgeFreeQuadruples G U).card

/- ## Endpoint weights at the two outsiders sharing a distance -/

def W (z : ℝ) : ℝ := (5 / 16) * tent (1 / 320) z + (11 / 16) * tent (186 / 320) z
def V (z : ℝ) : ℝ := (11 / 16) * min (320 * 79 / 186 ^ 2) (tent (186 / 320) z)
def endpoint (R z : ℝ) : ℝ :=
  if 0 ≤ z ∧ z ≤ R then (max 0 (1 - 320 * min z (R - z) / 82)) ^ 2 else 0
def score (R y z image : ℝ) : ℝ := W (z - y) + V (z - y) * (endpoint R y - endpoint R image)
def point (M : ℕ) (R : ℝ) (a : ℤ) : ℝ := R * ((a : ℝ) - 1 / 2) / M
def excessBound (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ Icc 1 M, ((diffCount S d).choose 2 : ℝ)

def totalScore (M : ℕ) (R : ℝ) (S B : Finset ℕ) (g : ℕ → Bool × ℤ) : ℝ :=
  let y := point M R
  (R / m M) ^ 2 * ((∑ a ∈ S, ∑ b ∈ S, W (y a - y b)) +
    ∑ x ∈ B, ∑ a ∈ S, score R (y x) (y a) (y (iso (g x) a)))

/-- E1. The energy upper bound (5), after cancelling the two signed transfers
at each repeated surviving distance. `point` also covers images outside the host. -/
def TransferBudget : Prop :=
  ∀ {M : ℕ} {R : ℝ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ},
    0 < M → 0 < R → S ⊆ host M → B ⊆ host M → Disjoint B S → Matched S B A g →
    totalScore M R S B g ≤
      R + (R / m M) ^ 2 * W 0 *
        (2 * ((((B ×ˢ S) \ A).card : ℝ)) + 2 * excessBound M S + S.card)

/- ## The integer grid, extending the two arms, and common-phase rounding -/

abbrev Nodes (n : ℕ) := Fin (n + 1)
def kn (r : ℕ) : ℕ := 5 * 186 ^ 2 * (1 - r) + 11 * (186 - r)
def bn (r : ℕ) : ℕ := 11 * min 79 (186 - r)
def pulse (u : ℤ) : ℕ := if -2 ≤ u ∧ u < 82 then (min 82 (82 - u).toNat) ^ 2 else 0
def envelope (n : ℕ) (u : ℤ) : ℕ := pulse u + pulse ((n : ℤ) - u - 2)
def kernelDen : ℕ := 16 * 186 ^ 2
def pDen : ℕ := kernelDen * 82 ^ 2
def kg (r : ℕ) : ℝ := (kn r : ℝ) / kernelDen
def bg (r : ℕ) : ℝ := (bn r : ℝ) / kernelDen
def centerWeight (i : ℕ) : ℝ := ((81 - i : ℕ) : ℝ) ^ 2 / 82 ^ 2
def shiftWeight {n : ℕ} (i : ℕ) (j : Nodes n) (l : ℤ) : ℝ :=
  bg (Nat.dist j.val i) * envelope n ((j.val : ℤ) + l) / 82 ^ 2
def pot {n : ℕ} (c : Nodes n → ℝ) (j : Nodes n) : ℝ :=
  ∑ k, kg (Nat.dist j.val k.val) * c k

/-- The two analytic charge tests (8) and (9) at a single reflected center. -/
def RowOK (n i : ℕ) (c : Nodes n → ℝ) : Prop :=
  (∀ j, 0 ≤ c j) ∧
  (∀ j, 1 ≤ pot c j + 160 * (kg (Nat.dist j.val i) + centerWeight i * bg (Nat.dist j.val i))) ∧
  ∀ l : ℤ, (∑ j, c j * pot c j) / 320 +
    (∑ j, (shiftWeight i j l * c j + 256 * (shiftWeight i j l) ^ 2)) ≤ (n : ℝ) / 320 - beta

def Shoulder {n : ℕ} (i cut : ℕ) (c : Nodes n → ℝ) : Prop :=
  ∀ j, Nat.dist j.val cut ≤ 186 → c j = 1 ∧ 186 ≤ Nat.dist j.val i

/-- Cross-multiplied tests at scale D. In the shift loop s = n + 2 + l,
so the two pulse costs are checked at the same translation. -/
def IntegerRow (n i D : ℕ) (c : Nodes n → ℕ) : Prop :=
  let Kc (j : Nodes n) := ∑ k, kn (Nat.dist j.val k.val) * c k
  let energy := ∑ j, c j * Kc j
  let eDen := 320 * kernelDen * D ^ 2
  let sDen := D * pDen ^ 2
  (∀ j, 2 * 82 ^ 2 * kernelDen * D ≤ 2 * 82 ^ 2 * Kc j +
    320 * D * (82 ^ 2 * kn (Nat.dist j.val i) + (81 - i) ^ 2 * bn (Nat.dist j.val i))) ∧
  ∀ s ≤ 2 * n + 2,
    let weight (j : Nodes n) := bn (Nat.dist j.val i) * envelope n ((j.val : ℤ) + s - n - 2)
    let price := ∑ j, (pDen * weight j * c j + 256 * D * (weight j) ^ 2)
    (1000 * energy + 243 * eDen) * sDen + 1000 * eDen * price ≤
      1000 * n * kernelDen * D ^ 2 * sDen

def BaseRows : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ 1860 → 320 ≤ a + b → (4 ∣ a + b ∨ b = 1860) →
    ∃ (D : ℕ) (c : Nodes (a + b) → ℕ), 0 < D ∧ IntegerRow (a + b) a D c ∧
      (b = 1860 → Shoulder a (a + 930) (fun j => (c j : ℝ) / D)) ∧
      (a = 1860 → Shoulder a (a - 930) (fun j => (c j : ℝ) / D))

def AllRows : Prop :=
  ∀ n i : ℕ, 320 ≤ n → 4 ∣ n → 2 * i ≤ n → ∃ c : Nodes n → ℝ, RowOK n i c

def RoundedLower : Prop :=
  ∀ n i : ℕ, 320 ≤ n → 4 ∣ n → 2 * i ≤ n → ∀ l : ℤ, ∀ z : Nodes n → ℝ, (∀ j, 0 ≤ z j) →
    2 * (∑ j, z j) - n + 320 * beta ≤ (∑ j, z j * pot z j) +
      320 * ∑ j, z j * (kg (Nat.dist j.val i) +
        centerWeight i * bg (Nat.dist j.val i) - shiftWeight i j l)

def ContinuousLower : Prop :=
  ∀ n : ℕ, 320 ≤ n → 4 ∣ n → let R := (n : ℝ) / 320
    ∀ y ∈ Set.Icc (0 : ℝ) R, ∀ (neg : Bool) (t : ℝ) (S : Finset ℕ) (z mass : ℕ → ℝ),
    (∀ j ∈ S, z j ∈ Set.Icc 0 R) → (∀ j ∈ S, 0 ≤ mass j) →
    2 * (∑ j ∈ S, mass j) - R + beta ≤
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
        ∑ j ∈ S, mass j * score R y (z j) (Erdos530Gap103.isoR neg t (z j))

/- ## Finite width and deletion -/

def maxRadius : ℝ := 2 * (delta : ℝ) / eta + rho
def incidenceError (w R : ℝ) : ℝ :=
  W 0 * (1536 / w ^ 4 + 8 * R * (1 / w ^ 14 + 3600 / w ^ 10 + 8 / w ^ 2) +
    R ^ 2 * (7680 / w ^ 7 + 6656 / w ^ 10 + 2 / w ^ 16))

def ScaledLower : Prop :=
  ∀ {M n : ℕ}, 0 < M → 320 ≤ n → 4 ∣ n → ∀ {b : ℝ}, 0 < b →
    ∀ {S B : Finset ℕ}, S ⊆ host M → B ⊆ host M → b * m M ≤ B.card →
    ∀ g : ℕ → Bool × ℤ, let R := (n : ℝ) / 320
      let v := R * b
      2 * v * (R / m M) * S.card - v ^ 2 * (R - beta) ≤ totalScore M R S B g

def PackedUpper : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
    ∀ P ∈ leaves C (lastLevel M), ∀ S ⊆ P.live, P.graph.IsIndepSet (S : Set ℕ) →
    (S.card : ℝ) ≤ 2 * m M → ∀ B ⊆ P.live \ S, ∀ R ∈ Set.Icc 1 maxRadius,
    (B.card : ℝ) ≤ 2 * m M / R →
      ∃ g : ℕ → Bool × ℤ, totalScore M R S B g ≤ R + incidenceError (w M) R

def LeafTail : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {U : Finset ℕ}, U ⊆ host M → ∀ G : SimpleGraph ℕ,
    let a : ℝ := (G.induce (U : Set ℕ)).indepNum
    a + (delta : ℝ) * ((U.card : ℝ) - a) ≤ (1 + eta) * m M →
    (deletionLaw (host M) delta).real
      {ω | (kappa - recFrac M) * m M ≤
        ((G.induce ((U \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-rate * m M)

def survivors (M : ℕ) (ω : Mask (host M)) := host M \ deleted (host M) ω

def host94 (N : ℕ) : ℕ := ⌊(N : ℝ) / q⌋₊

end

end ErdosSwarm.Erdos530Gap94
