import ErdosSwarm.Erdos530Gap96.Main96

/-!
# Finite 47/50 row for Erdős #530

Interfaces for the proof in `experiments/erdos530/upper-slope/NOTES.md`.
`PLAN.md` gives the proof outlines, dependencies, and finite grid measurements.
This standalone module contains open proof obligations. The library root
imports the proved Gap96 theorem. The last proof below assembles this plan.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples leaves iso isoR)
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

theorem seed_facts : SeedFacts := by sorry

/-- S2. A single decoder per seed works for all independent targets in its graph.
The terminal remainder and the positive answers suffice to reconstruct a container. -/
def GraphRecords : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ T ⊆ host M, IsSidon (T : Set ℕ) → T.card = firstSize M →
    ∃ decode : Finset ℕ → Finset ℕ, ∀ J ⊆ host M \ T, (seedGraph T).IsIndepSet (J : Set ℕ) →
      ∃ F ⊆ J, (F.card : ℝ) ≤ 1 + 4 * w M ^ 4 * Real.log M ∧
        J ⊆ F ∪ decode F ∧ decode F ⊆ host M \ T ∧
        ((decode F).card : ℝ) ≤ 4 * M / (T.card : ℝ)

theorem graph_records (_h : SeedFacts) : GraphRecords := by sorry

/-- S3. Count size-h seeds and positive-answer sets, then take their decoded unions. -/
theorem first_cover (_hs : SeedFacts) (_hr : GraphRecords) {M : ℕ} (_hm : LargeHost M) :
    Cover M (outerSize M) (6 * w M ^ 18) (firstCost M) := by sorry

/- ## Five-rule leaves and packing with the partner map retained -/

/-- F1. This choice of level gives the paper's entropy budget using the
accepted factor 18 in the two level-generic record theorems. -/
theorem scaled_records {u : ℝ} (hu : 12 ≤ u) (C I : Finset ℕ)
    (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ)) :
    ((follow C (level u) I).1.fixed.card : ℝ) ≤ (12 / u) * C.card ∧
      ((leaves C (level u)).card : ℝ) ≤
        Real.exp ((12 / u) * C.card * (1 - Real.log (12 / u))) := by
  have hu0 : 0 < u := by linarith
  have hceil : 3 * u / 2 ≤ (level u : ℝ) := Nat.le_ceil _
  have hl : 3 ≤ level u := by exact_mod_cast (show (3 : ℝ) ≤ level u by linarith)
  have hr : 0 < 12 / u := by positivity
  have hr1 : 12 / u ≤ 1 := (div_le_one hu0).mpr hu
  have h18 : 18 ≤ (12 / u) * level u := by
    calc (18 : ℝ) = (12 / u) * (3 * u / 2) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hceil hr.le
  exact ⟨Erdos530Gap103.fixed_card_le_of_level hl h18 hI hs,
    Erdos530Gap103.leaf_count_of_level C hl hr hr1 h18⟩

def RepBound (S : Finset ℕ) (J : ℝ) : Prop :=
  (∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) ∧ ∀ j, (sumCount S j : ℝ) ≤ J

/-- F2. The thresholds on matched pairs use the terminal state of the actual
five-rule run. Its global quadruple count alone would give a weaker bound. -/
def LocalReps : Prop :=
  ∀ {C : Finset ℕ} {L : ℕ}, 12 ≤ L → ∀ P ∈ leaves C L, ∀ S ⊆ P.live,
    P.graph.IsIndepSet (S : Set ℕ) → RepBound S (3 * (L : ℝ) ^ 2)

theorem local_reps : LocalReps := by sorry

/-- F3. Census on the entire live set. The ambient cap may be larger than the
actual number of vertices. This allows a small or empty input container. -/
def Census : Prop :=
  ∀ {M L : ℕ} {C : Finset ℕ} {cap : ℝ}, C ⊆ host M → (C.card : ℝ) ≤ cap →
    12 ≤ L → 16 * (L : ℝ) ^ 2 ≤ cap → ∀ P ∈ leaves C L,
      P.fixed ∪ P.live ⊆ C ∧ (∀ x ∈ P.live, (P.live.filter (P.graph.Adj x)).card ≤ L) ∧
      ((edgeFreeQuadruples P.graph P.live).card : ℝ) ≤ cap * (L : ℝ) ^ 3 ∧
      (progCount P.live : ℝ) ^ 2 ≤ 39 * cap ^ 3 * L

theorem terminal_census : Census := by sorry

def loss (B S : Finset ℕ) (L : ℕ) (J H P Q : ℝ) : ℝ :=
  8 * (B.card : ℝ) ^ 2 * J * S.card / H ^ 2 +
    B.card * (L : ℝ) * (1 + 300 * J + 8 * H) + 48 * P + 100 * Q

/-- Distances avoid the seed, and every other incidence at a given distance
is the particular partner prescribed by the outsider's isometry. -/
def Matched (S B : Finset ℕ) (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ) : Prop :=
  A ⊆ B ×ˢ S ∧
    (∀ p ∈ A, ∀ a ∈ S, ∀ b ∈ S, ((a : ℤ) - b).natAbs ≠ ((p.1 : ℤ) - p.2).natAbs) ∧
    ∀ p ∈ A, ∀ r ∈ A, p ≠ r → ((p.1 : ℤ) - p.2).natAbs = ((r.1 : ℤ) - r.2).natAbs →
      (r.1 : ℤ) = iso (g p.1) p.2 ∧ (r.2 : ℤ) = iso (g p.1) p.1

def MappedPacking : Prop :=
  ∀ {U S B : Finset ℕ} {G : SimpleGraph ℕ} {L : ℕ} {J H : ℝ},
    S ⊆ U → G.IsIndepSet (S : Set ℕ) → B ⊆ U \ S → RepBound S J →
    (∀ v ∈ U, (U.filter (G.Adj v)).card ≤ L) → 1 ≤ H → 2 * (B.card : ℝ) * J ≤ H ^ 2 →
    ∃ (A : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), Matched S B A g ∧
      (((B ×ˢ S) \ A).card : ℝ) ≤ loss B S L J H (progCount U) (edgeFreeQuadruples G U).card

/-- P1. Use the public partner-returning core before the Gap96 wrapper
projects its conclusion to a bound of two incidences per distance. -/
theorem mapped_packing : MappedPacking := by
  intro U S B G L J H hSU hind hBU hrep hdeg hH hsep
  obtain ⟨Λ, Z, hZB, hZ, _, hinv, hlight, huniq⟩ :=
    Erdos530Gap96.packed_heavy_list_of_common_hits
      (fun _ _ h => Erdos530Gap96.card_hits_inter_le hrep.1 hrep.2 h) hH hsep
  have hsmall : B \ Z ⊆ B := sdiff_subset
  have hit := fun g => Erdos530Gap103.hits_mono (S := S) hsmall g
  obtain ⟨A, g, hA, hbad, havoid, hpartner⟩ := Erdos530Gap96.Discard96.discard_core
    hSU hind (hsmall.trans hBU) hrep.1 hrep.2 hdeg hinv
    (fun g hg => (Nat.cast_le.mpr (card_le_card (hit g))).trans_lt (hlight g hg))
    (fun x hx g hg k hk hxg hxk => huniq x hx g hg k hk (hit g hxg) (hit k hxk))
  have hAB : A ⊆ B ×ˢ S := hA.trans (product_subset_product_left hsmall)
  refine ⟨A, g, ⟨hAB, havoid, hpartner⟩, ?_⟩
  have hcard : ((B ×ˢ S) \ A).card = Z.card * S.card + ((((B \ Z) ×ˢ S) \ A).card) := by
    have h₁ := card_sdiff_add_card_eq_card hAB
    have h₂ := card_sdiff_add_card_eq_card hA
    have h₃ := congrArg (· * S.card) (card_sdiff_add_card_eq_card hZB)
    simp only [card_product, Nat.add_mul] at h₁ h₂ h₃
    omega
  have hJ : 0 ≤ J := (Nat.cast_nonneg _).trans (hrep.1 1 one_pos)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hprod : ((B \ Z).card : ℝ) * L * (1 + 4 * J + 4 * H) ≤
      B.card * (L : ℝ) * (1 + 300 * J + 8 * H) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsmall)) hL
    · linarith
    · linarith
    · positivity
  rw [hcard, Nat.cast_add, Nat.cast_mul]
  unfold loss
  have hz := mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg S.card)
  rw [div_mul_eq_mul_div] at hz
  have hP : (0 : ℝ) ≤ progCount U := Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ (edgeFreeQuadruples G U).card := Nat.cast_nonneg _
  linarith only [hz, hbad, hprod, hP, hQ]

def OuterLeafSize : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C I : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 6 * w M ^ 18 →
    I ⊆ C → IsSidon (I : Set ℕ) → outerSize M ≤ I.card →
    let P := (follow C (firstLevel M) I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < 4 * m M

/-- C1. First refinement of a seed container. Only targets of size at least
`outerSize M` need a narrow output. -/
theorem outer_leaf_size (_hc : Census) (_hp : MappedPacking) : OuterLeafSize := by sorry

def OuterCover : Prop :=
  ∀ {M : ℕ}, LargeHost M → Cover M (outerSize M) (4 * m M) (outerCost M)

/-- C2. Take the union of the narrow leaf outputs over the first containers. -/
theorem outer_cover_of_parts
    (_hfirst : ∀ {M : ℕ}, LargeHost M → Cover M (outerSize M) (6 * w M ^ 18) (firstCost M))
    (_hsize : OuterLeafSize) : OuterCover := by sorry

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

theorem transfer_budget : TransferBudget := by sorry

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

/-- G1. The finite replay and its coverage, including off-stride stretching bases. -/
theorem base_rows : BaseRows := by sorry

/-- G2. Decode one integer witness. Shifts outside the tested range cost zero. -/
theorem row_of_integer {n i D : ℕ} {c : Nodes n → ℕ} (_hn : 320 ≤ n) (_hD : 0 < D)
    (_hr : IntegerRow n i D c) : RowOK n i (fun j => (c j : ℝ) / D) := by sorry

def AllRows : Prop :=
  ∀ n i : ℕ, 320 ≤ n → 4 ∣ n → 2 * i ≤ n → ∃ c : Nodes n → ℝ, RowOK n i c

/-- G3. Insert unit charges at the cuts. Track the common shift price as the
endpoint pulses move apart. -/
theorem stretch_rows (_hb : BaseRows) (_hd : type_of% @row_of_integer) : AllRows := by sorry

def RoundedLower : Prop :=
  ∀ n i : ℕ, 320 ≤ n → 4 ∣ n → 2 * i ≤ n → ∀ l : ℤ, ∀ z : Nodes n → ℝ, (∀ j, 0 ≤ z j) →
    2 * (∑ j, z j) - n + 320 * beta ≤ (∑ j, z j * pot z j) +
      320 * ∑ j, z j * (kg (Nat.dist j.val i) +
        centerWeight i * bg (Nat.dist j.val i) - shiftWeight i j l)

/-- G4. Use the Gram matrix of length-186 windows, with diagonal 5/16,
and complete the scalar square at each node. -/
theorem rounded_lower (_hr : AllRows) : RoundedLower := by sorry

def ContinuousLower : Prop :=
  ∀ n : ℕ, 320 ≤ n → 4 ∣ n → let R := (n : ℝ) / 320
    ∀ y ∈ Set.Icc (0 : ℝ) R, ∀ (neg : Bool) (t : ℝ) (S : Finset ℕ) (z mass : ℕ → ℝ),
    (∀ j ∈ S, z j ∈ Set.Icc 0 R) → (∀ j ∈ S, 0 ≤ mass j) →
    2 * (∑ j ∈ S, mass j) - R + beta ≤
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
        ∑ j ∈ S, mass j * score R y (z j) (isoR neg t (z j))

/-- G5. Simultaneously round the center and all atoms. Keep their endpoint
weights at their physical positions while interpolating both kernels. -/
theorem continuous_lower (_hg : RoundedLower) : ContinuousLower := by sorry

/- ## Finite width and deletion -/

def maxRadius : ℝ := 2 * (delta : ℝ) / eta + rho
def incidenceError (w R : ℝ) : ℝ :=
  W 0 * (1536 / w ^ 4 + 8 * R * (1 / w ^ 14 + 3600 / w ^ 10 + 8 / w ^ 2) +
    R ^ 2 * (7680 / w ^ 7 + 6656 / w ^ 10 + 2 / w ^ 16))

def alpha (P : Leaf) : ℕ := (P.graph.induce (P.live : Set ℕ)).indepNum

def AlphaUpper : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
    ∀ P ∈ leaves C (lastLevel M), (alpha P : ℝ) ≤ (1 + eta / 2) * m M

/-- W1. Apply the accepted interval bound to a maximum independent set. -/
theorem alpha_upper (_hc : Census) : AlphaUpper := by sorry

def PackedUpper : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
    ∀ P ∈ leaves C (lastLevel M), ∀ S ⊆ P.live, P.graph.IsIndepSet (S : Set ℕ) →
    (S.card : ℝ) ≤ 2 * m M → ∀ B ⊆ P.live \ S, ∀ R ∈ Set.Icc 1 maxRadius,
    (B.card : ℝ) ≤ 2 * m M / R →
      ∃ g : ℕ → Bool × ℤ, totalScore M R S B g ≤ R + incidenceError (w M) R

/-- W2. Substitute the final census and H = w¹² into (1) and (5). -/
theorem packed_upper (_hc : Census) (_hr : LocalReps) (_hp : MappedPacking)
    (_hb : TransferBudget) : PackedUpper := by sorry

def ScaledLower : Prop :=
  ∀ {M n : ℕ}, 0 < M → 320 ≤ n → 4 ∣ n → ∀ {b : ℝ}, 0 < b →
    ∀ {S B : Finset ℕ}, S ⊆ host M → B ⊆ host M → b * m M ≤ B.card →
    ∀ g : ℕ → Bool × ℤ, let R := (n : ℝ) / 320
      let v := R * b
      2 * v * (R / m M) * S.card - v ^ 2 * (R - beta) ≤ totalScore M R S B g

/-- W3. Apply (6) with atom mass R/(mv), once at each outsider. -/
theorem scaled_lower (_h : ContinuousLower) : ScaledLower := by sorry

/-- W4. The closest multiple of 1/80 to 1/b, including b = 1 and ties. -/
theorem nearest_radius {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ n : ℕ, 320 ≤ n ∧ 4 ∣ n ∧ |(n : ℝ) / 320 - 1 / b| ≤ rho := by
  let k := ⌊80 / b + 1 / 2⌋₊
  have hu : (80 : ℝ) ≤ 80 / b := (le_div_iff₀ hb).mpr (by linarith)
  have hlo : (k : ℝ) ≤ 80 / b + 1 / 2 := Nat.floor_le (by positivity)
  have hhi : 80 / b + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : 80 ≤ k := Nat.le_floor (by push_cast; linarith)
  refine ⟨4 * k, by omega, dvd_mul_right _ _, ?_⟩
  rw [abs_le]
  push_cast
  unfold rho
  rw [show 80 / b = 80 * (1 / b) by ring] at hlo hhi
  constructor <;> linarith only [hlo, hhi]

/-- W5. Equation (11) has enough slack at both endpoints of this radius interval. -/
theorem error_row {M : ℕ} (hm : LargeHost M) {R : ℝ} (hR : R ∈ Set.Icc 1 maxRadius) :
    incidenceError (w M) R < 2 * eta * (1 - rho) * R := by
  let t : ℝ := 2 ^ 14
  have ht : 0 < t := by norm_num [t]
  have hw : t ≤ w M := (scale_facts hm).1
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR.1
  have peak : W 0 = 9410 / 93 := by norm_num [W, tent]
  let A := 1536 / t ^ 4
  let B := 8 * (1 / t ^ 14 + 3600 / t ^ 10 + 8 / t ^ 2)
  let C := 7680 / t ^ 7 + 6656 / t ^ 10 + 2 / t ^ 16
  have hABC : (9410 / 93 : ℝ) * (A + B + maxRadius * C) < 2 * eta * (1 - rho) := by
    norm_num [A, B, C, t, maxRadius, delta, eta, rho]
  have hA : A ≤ R * A := le_mul_of_one_le_left (by dsimp [A]; positivity) hR.1
  have hC : R * C ≤ maxRadius * C := mul_le_mul_of_nonneg_right hR.2 (by dsimp [C]; positivity)
  calc incidenceError (w M) R ≤ incidenceError t R := by
         unfold incidenceError
         rw [peak]
         gcongr
       _ = (9410 / 93) * (A + R * B + R * (R * C)) := by
         dsimp [incidenceError, A, B, C]; rw [peak]; ring
       _ ≤ (9410 / 93) * (R * A + R * B + R * (maxRadius * C)) :=
         mul_le_mul_of_nonneg_left
           (add_le_add (add_le_add hA le_rfl) (mul_le_mul_of_nonneg_left hC hR₀.le)) (by norm_num)
       _ = (9410 / 93) * (A + B + maxRadius * C) * R := by ring
       _ < _ := mul_lt_mul_of_pos_right hABC hR₀

def FiniteWidth : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 4 * m M →
    ∀ P ∈ leaves C (lastLevel M), (kappa - recFrac M) * m M ≤ alpha P →
      (alpha P : ℝ) + (delta : ℝ) * ((P.live.card : ℝ) - alpha P) < (1 + eta) * m M

/-- W6. If the width fails, select ceil(bm) outsiders for
b = (1 - α/m + η)/δ. The two bounds on the same weighted score contradict W5. -/
theorem width_of_bounds (_hc : Census) (_ha : AlphaUpper) (_hu : PackedUpper)
    (_hl : ScaledLower) (_he : type_of% @error_row) : FiniteWidth := by sorry

/-- T1. The entropy budget includes the price of conditioning on exactly N survivors. -/
theorem count_rate {M : ℕ} (hm : LargeHost M) :
    outerCost M + finalCost M + Real.log ((M : ℝ) + 1) < rate * m M := by
  let t : ℝ := 2 ^ 14
  let z := w M / t
  let K : ℝ := 224 * (7 / 10)
  obtain ⟨htw, hw16⟩ := scale_facts hm
  have ht : 0 < t := by norm_num [t]
  have hz : 1 ≤ z := (one_le_div ht).mpr htw
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hw : w M = t * z := by dsimp [z]; field_simp
  have hlog₂ : Real.log 2 ≤ 7 / 10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlog : Real.log (m M) ≤ K * z := by
    rw [← hw16, Real.log_pow, hw, Real.log_mul ht.ne' hz₀.ne', show t = (2 : ℝ) ^ 14 from rfl,
      Real.log_pow]
    dsimp [K]
    linarith only [hlog₂, Real.log_le_sub_one_of_pos hz₀, hz]
  have hlogM : Real.log M ≤ 2 * K * z := by
    rw [m, Real.log_sqrt (Nat.cast_nonneg M)] at hlog
    calc Real.log M = 2 * (Real.log M / 2) := by ring
         _ ≤ 2 * (K * z) := mul_le_mul_of_nonneg_left hlog (by norm_num)
         _ = _ := by ring
  have hM : (2 : ℝ) ≤ M := by
    have hm' : (2 : ℝ) ≤ m M := (by norm_num : (2 : ℝ) ≤ 2 ^ 224).trans hm
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hm' 2
    rw [Real.sq_sqrt (Nat.cast_nonneg M)] at hs
    linarith
  have hmode : Real.log ((M : ℝ) + 1) ≤ 2 * Real.log M := by
    have hh : (M : ℝ) + 1 ≤ (M : ℝ) ^ 2 := by nlinarith only [hM, sq_nonneg ((M : ℝ) - 2)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hh
  have hmodeCount : outerCost M + finalCost M + Real.log ((M : ℝ) + 1) ≤
      w M ^ 14 * (122 + 105 / 4 * Real.log (m M)) +
        (4 + 4 * w M ^ 4 * Real.log M) * Real.log M := by
    refine (add_le_add (le_refl (outerCost M + finalCost M)) hmode).trans_eq ?_
    unfold outerCost firstCost finalCost recFrac
    rw [← hw16]
    have hw₀ : w M ≠ 0 := (ht.trans_le htw).ne'
    field_simp
    ring
  have hK : 0 ≤ K := by norm_num [K]
  have ht₀ : 0 ≤ t := ht.le
  have hbig :
      122 * t ^ 14 + (105 / 4 * K * t ^ 14) + 8 * K + 16 * t ^ 4 * K ^ 2 < rate * t ^ 16 := by
    norm_num [t, K, rate]
  calc
    _ ≤ _ := hmodeCount
    _ ≤ (t * z) ^ 14 * (122 + 105 / 4 * (K * z)) +
        (4 + 4 * (t * z) ^ 4 * (2 * K * z)) * (2 * K * z) := by
        rw [hw]
        gcongr
    _ = 122 * t ^ 14 * z ^ 14 + (105 / 4 * K * t ^ 14) * z ^ 15 +
          (8 * K) * z ^ 1 + (16 * t ^ 4 * K ^ 2) * z ^ 6 := by ring
    _ ≤ 122 * t ^ 14 * z ^ 16 + (105 / 4 * K * t ^ 14) * z ^ 16 +
          (8 * K) * z ^ 16 + (16 * t ^ 4 * K ^ 2) * z ^ 16 := by
        gcongr <;> norm_num
    _ = (122 * t ^ 14 + (105 / 4 * K * t ^ 14) + 8 * K + 16 * t ^ 4 * K ^ 2) * z ^ 16 := by ring
    _ < (rate * t ^ 16) * z ^ 16 := mul_lt_mul_of_pos_right hbig (pow_pos hz₀ _)
    _ = rate * m M := by rw [← hw16, hw, mul_pow]; ring

open private log_cubic_bounds from ErdosSwarm.Erdos530Gap78.Parameters in
/-- T2. A single rational tilt works throughout the finite row. -/
theorem tilt_rate {M : ℕ} (hm : LargeHost M) :
    rate ≤ (kappa - recFrac M) * Real.log tilt - (1 + eta) * Real.log (1 + q * (tilt - 1)) := by
  have hf : recFrac M ≤ 48 / (2 : ℝ) ^ 28 := by
    have hw := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 ^ 14) (scale_facts hm).1 2
    rw [← pow_mul] at hw
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hw
  have ht : 18018421 / 10 ^ 9 ≤ Real.log tilt :=
    le_trans (by norm_num [tilt]) (log_cubic_bounds (z := tilt) (by norm_num [tilt])
      (by norm_num [tilt])).1
  have hA : Real.log (1 + q * (tilt - 1)) ≤ 15846938 / 10 ^ 9 :=
    (log_cubic_bounds (z := 1 + q * (tilt - 1)) (by norm_num [q, delta, tilt])
      (by norm_num [q, delta, tilt])).2.trans (by norm_num [q, delta, tilt])
  have hk := sub_le_sub_left hf kappa
  have hpos : 0 ≤ kappa - 48 / (2 : ℝ) ^ 28 := by norm_num [kappa, q, delta]
  calc rate ≤ (kappa - 48 / (2 : ℝ) ^ 28) * (18018421 / 10 ^ 9) -
          (1 + eta) * (15846938 / 10 ^ 9) := by norm_num [rate, kappa, q, delta, eta]
       _ ≤ _ := sub_le_sub (mul_le_mul hk ht (by norm_num) (hpos.trans hk))
         (mul_le_mul_of_nonneg_left hA (by norm_num [eta]))

def LeafTail : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {U : Finset ℕ}, U ⊆ host M → ∀ G : SimpleGraph ℕ,
    let a : ℝ := (G.induce (U : Set ℕ)).indepNum
    a + (delta : ℝ) * ((U.card : ℝ) - a) ≤ (1 + eta) * m M →
    (deletionLaw (host M) delta).real
      {ω | (kappa - recFrac M) * m M ≤
        ((G.induce ((U \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-rate * m M)

/-- T3. Apply the accepted exponential graph tail with y = 56/55. -/
theorem leaf_tail (_h : Erdos530Gap78.IndepTail) (_ht : type_of% @tilt_rate) :
    LeafTail := by sorry

def survivors (M : ℕ) (ω : Mask (host M)) := host M \ deleted (host M) ω

/-- T4. Union bound over the outer cover and the final leaves. An unretained
leaf cannot contribute an independent set of the required size. -/
theorem large_event (_ho : OuterCover) (_hw : FiniteWidth) (_ht : LeafTail)
    (_hc : type_of% @count_rate) {M : ℕ} (_hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) := by sorry

def host94 (N : ℕ) : ℕ := ⌊(N : ℝ) / q⌋₊

/-- H1. A mode of Bin(M,q) has mass at least 1/(M+1). With the chosen floor,
N < (M+1)q < N+1. -/
theorem exact_size_mass (N : ℕ) :
    let M := host94 N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) delta).real {ω | (survivors M ω).card = N} := by
  sorry

/-- H2. Floor and coefficient inequalities for the exact-size host. -/
theorem host_bounds (N : ℕ) (hN : 2 ^ 448 ≤ N) :
    let M := host94 N
    LargeHost M ∧ M ≤ 2 * N ∧ kappa * m M ≤ (47 / 50 : ℝ) * Real.sqrt N := by
  let M := host94 N
  have hq : 0 < q := by norm_num [q, delta]
  have hNM : N ≤ M := Nat.le_floor <| (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg N) (by norm_num [q, delta]))
  have hfloor : (M : ℝ) * q ≤ N := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
  have hN' : (2 : ℝ) ^ 448 ≤ N := by exact_mod_cast hN
  refine ⟨Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hN'.trans (by exact_mod_cast hNM)),
    ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ q by norm_num [q, delta])
        (Nat.cast_nonneg (α := ℝ) M)
    exact_mod_cast (show (M : ℝ) ≤ 2 * N by linarith only [hh, hfloor])
  · apply (sq_le_sq₀ (mul_nonneg (by norm_num [kappa, q, delta]) (Real.sqrt_nonneg M))
      (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg N)]
    have hk : kappa ^ 2 ≤ (47 / 50 : ℝ) ^ 2 * q := by norm_num [kappa, q, delta]
    calc kappa ^ 2 * M ≤ ((47 / 50 : ℝ) ^ 2 * q) * M :=
           mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
         _ = (47 / 50 : ℝ) ^ 2 * (M * q) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hfloor (by positivity)

/-- H3. The strict comparison of the two events gives a host of exactly N points. -/
theorem host_of_events (N : ℕ) (hN : 2 ^ 448 ≤ N)
    (hbad : (deletionLaw (host (host94 N)) delta).real
      {ω | containsSidon (survivors (host94 N) ω) (target (host94 N))} <
        1 / ((host94 N : ℝ) + 1)) (hmass : type_of% @exact_size_mass) :
    ∃ B ⊆ host (2 * N), B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (47 / 50 : ℝ) * Real.sqrt N := by
  let M := host94 N
  let μ := deletionLaw (host M) delta
  have hex : ∃ ω, (survivors M ω).card = N ∧ ¬containsSidon (survivors M ω) (target M) := by
    by_contra! h
    have hsub : {ω | (survivors M ω).card = N} ⊆
        {ω | containsSidon (survivors M ω) (target M)} := fun _ hω => h _ hω
    exact (not_le_of_gt hbad) ((hmass N).trans (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)))
  obtain ⟨ω, hcard, habs⟩ := hex
  obtain ⟨_, hMN, hk⟩ := host_bounds N hN
  exact trim_survivors (A := survivors M ω) sdiff_subset hcard.ge hMN habs (by simpa using hk)

/-- Assembly of the proposed bound. The open obligations are listed in PLAN.md. -/
theorem visible_gap_94 :
    ∀ N : ℕ, 2 ^ 448 ≤ N → (Erdos530FC.ell N : ℝ) < (47 / 50) * Real.sqrt N := by
  intro N hN
  have ho : OuterCover := outer_cover_of_parts (first_cover seed_facts (graph_records seed_facts))
    (outer_leaf_size terminal_census mapped_packing)
  have hg : ContinuousLower := continuous_lower (rounded_lower (stretch_rows base_rows @row_of_integer))
  have hw : FiniteWidth := width_of_bounds terminal_census (alpha_upper terminal_census)
    (packed_upper terminal_census local_reps mapped_packing transfer_budget)
    (scaled_lower hg) @error_row
  have ht : LeafTail := leaf_tail Erdos530Gap78.indepTail_holds @tilt_rate
  obtain ⟨B, _, hB, hs⟩ := host_of_events N hN
    (large_event ho hw ht @count_rate (host_bounds N hN).1) exact_size_mass
  exact ell_lt_of_host hB hs

end

end ErdosSwarm.Erdos530Gap94
