import ErdosSwarm.Erdos530Gap78.Main78

/-!
# Plan for `ℓ(N) < (74/75)·√N` in Erdős #530 (the `K = 5.998` cover)

This file is a **plan**: it is not imported from `ErdosSwarm.lean`, and every `sorry` in it
is one of the new lemmas listed in `PLAN.md` (same folder). The wiring theorems
`cover75`, `visible_gap_75_720`, `cover75At512` and `visible_gap_75` have no `sorry` of
their own, so the file shows that the lemmas imply the targets. Check it with
`lake env lean ErdosSwarm/Erdos530Gap75/Plan.lean` after `lake build`.

Paper proof: `experiments/erdos530/upper-smaller-k3/NOTES.md` (Theorem 1 at `R = 32`,
`K = 2999/500`; Theorem 2 gives `0.986629 < 74/75` for `N ≥ 2^512`). The formalization keeps
the whole second stage of the 77/78 proof (`Erdos530Gap78`): the refined pairs, the size
bound `graph_size_96` and the exponential moment are used unchanged. Three things are new:

* the kernel (1) of the note and the **coupled-shift score**: the share of a repeated
  distance is read from an allocation table chosen by the overlap of the two rounded hosts
  (§2 of the note), and the continuous score is its average over the rounding shift;
* the grid inequality for that table (§3, the `R = 32` certificate);
* the deletion parameters (`δ = 0.03596`), and for `2^512` the three-pass outer cover of
  `experiments/erdos530/upper-threshold-k7/NOTES.md` §1 in place of the two-stage cover.

Targets: `visible_gap_75_720` (milestone, `N ≥ 2^720`, the cover of `Erdos530Gap103`) and
`visible_gap_75` (`N ≥ 2^512`).
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (tau recordLog coord iso isoInv isoR)
open ErdosSwarm.Erdos530Gap78 (IndepTail RefinedCount RefinedLeaf GraphSize96 refinedLog tilt
  indepTail_holds refined_count refined_leaf graphSize96_holds)

noncomputable section

set_option exponentiation.threshold 1024

/- ## Constants, kernel and grid (note §1, §2) -/

/-- The covering coefficient of Theorem 1 of the note. -/
def K : ℝ := 2999 / 500

/-- The exceptional coefficient `s = 6997/1000` of §1. -/
def sCoef : ℝ := 6997 / 1000

/-- The allowance `ε = 1/1250` of §1. -/
def eps : ℝ := 1 / 1250

/-- The unit-integral tent `T_h(d) = (1 − |d|/h)₊ / h`. -/
def tent (h y : ℝ) : ℝ := max 0 (1 - |y| / h) / h

/-- The kernel (1): `W = T_{1/16}/4 + (4T₁ + 2T₂ + 7T₃ + 10T₄ + 5T₅ + 37T₆ + 10T₇)/100`.
`W(0) = 2929/700`. -/
def kernel (y : ℝ) : ℝ :=
  tent (1 / 16) y / 4 +
    (4 * tent 1 y + 2 * tent 2 y + 7 * tent 3 y + 10 * tent 4 y + 5 * tent 5 y +
      37 * tent 6 y + 10 * tent 7 y) / 100

/-- `Q_W` of §1: the kernel weight of the positive integers that are not differences of
`S`. -/
def missingWeight (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 M).filter (fun d => ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d),
    kernel (32 * (d : ℝ) / M)

/-- The kernel on the mesh `1/16`: `w_d = W(d/16)`. The grid nodes are `0, …, 512`. -/
def gridWeight (n : ℤ) : ℝ := kernel ((n : ℝ) / 16)

/-- An allocation table: a height `P_l(i, d) ∈ [0, 1]` for each overlap `l`, outsider node
`i` and signed displacement `d` (§2). The charging identity holds for every table; only the
grid inequality depends on the published one. -/
structure Allocation where
  /-- The height `P_l(i, d)`. -/
  height : ℕ → ℤ → ℤ → ℝ
  mem : ∀ l i d, height l i d ∈ Set.Icc (0 : ℝ) 1

/-- `l = |I| − 1` for `I = J ∩ T⁻¹(J)`, `J = [0, 512]`, `T = iso g`. -/
def overlap (g : Bool × ℤ) : ℤ :=
  if g.1 then (if g.2 ≤ 512 then g.2 else 1024 - g.2) else 512 - |g.2|

/-- Whether the overlap `I` sits at the right end of `J` (then nodes are numbered from
`512` downwards, so that `I = [0, l]` in the numbering). -/
def flipped (g : Bool × ℤ) : Prop := if g.1 then 512 < g.2 else g.2 < 0

instance (g : Bool × ℤ) : Decidable (flipped g) := by unfold flipped; infer_instance

/-- The numbering of the physical host that starts at its endpoint in the overlap. -/
def num (g : Bool × ℤ) (j : ℤ) : ℤ := if flipped g then 512 - j else j

/-- The share (5) in numbered coordinates: full credit outside the overlap, and
`[1 + P_l(i, d) − P_l(l − j, d)]/2` with `d = j − i` inside. -/
def shareNum (P : Allocation) (l i j : ℤ) : ℝ :=
  if l < j then 1
  else (1 + P.height l.toNat i (j - i) - P.height l.toNat (l - j) (j - i)) / 2

/-- The share `H` of the incidence (outsider node `i`, seed node `j`) for the integer
isometry `g`; at full overlap the average over the two numberings. -/
def share (P : Allocation) (g : Bool × ℤ) (i j : ℤ) : ℝ :=
  if overlap g = 512 then (shareNum P 512 i j + shareNum P 512 (512 - i) (512 - j)) / 2
  else shareNum P (overlap g) (num g i) (num g j)

/-- The rounded score `w_d · H` of §2. -/
def nodeScore (P : Allocation) (i : ℤ) (g : Bool × ℤ) (j : ℤ) : ℝ :=
  gridWeight (j - i) * share P g i j

/-- The integer isometry (4) induced by `y ↦ ±y + r` and the shift `v`:
`T(j) = σj − ⌊σv − 16r⌋ − 1_{σ = −1}`. -/
def gridIso (neg : Bool) (r v : ℝ) : Bool × ℤ :=
  (neg, -⌊(if neg then -v else v) - 16 * r⌋ - if neg then 1 else 0)

/-- The rounded score at shift `v`, with `r_v(y) = ⌊16y + v⌋`. -/
def roundedScore (P : Allocation) (t y : ℝ) (neg : Bool) (r v : ℝ) : ℝ :=
  nodeScore P ⌊16 * t + v⌋ (gridIso neg r v) ⌊16 * y + v⌋

/-- The score `L(t, y; g)` of §2: the expectation of the rounded score over the shift. -/
def score (P : Allocation) (t y : ℝ) (neg : Bool) (r : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, roundedScore P t y neg r v

/-- The real translation part of the integer isometry `g` in the coordinates `coord M`
(`Erdos530Gap103.coord_iso`). -/
def isoShift (M : ℕ) (g : Bool × ℤ) : ℝ :=
  if g.1 then 32 * ((g.2 : ℝ) - 1) / M else 32 * (g.2 : ℝ) / M

/- ## Stage 1: the cover with `K = 5.998` -/

/-- **A1a** (starter). (5) of the note: at a repeated distance the two shares add to one,
for every table. The inverse incidence has outsider `T(j)` and seed point `T(i)`. -/
theorem share_add_share (P : Allocation) (g : Bool × ℤ) {i j : ℤ}
    (hi : i ∈ Icc (0 : ℤ) 512) (hj : j ∈ Icc (0 : ℤ) 512)
    (hgi : iso g i ∈ Icc (0 : ℤ) 512) (hgj : iso g j ∈ Icc (0 : ℤ) 512) :
    share P g i j + share P (isoInv g) (iso g j) (iso g i) = 1 := by
  sorry

/-- The statement of the charging lemma: property 1 of §1 summed over the retained
incidences, as `Erdos530Gap78.second_occurrence` with the coupled-shift score. -/
def Charging (P : Allocation) : Prop :=
  ∀ {M : ℕ} {S B : Finset ℕ} {Pr : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (_hS : S ⊆ host M) (_hB : B ⊆ host M \ S) (_hP : Pr ⊆ B ×ˢ S)
    (_hD : ∀ p ∈ Pr, ∀ a ∈ S, ∀ a' ∈ S,
      ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs)
    (_hg : ∀ p ∈ Pr, ∀ p' ∈ Pr, p ≠ p' →
      ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
        (p'.1 : ℤ) = iso (g p.1) p.2 ∧ (p'.2 : ℤ) = iso (g p.1) p.1),
    ∑ x ∈ B, ∑ a ∈ S, score P (coord M x) (coord M a) (g x).1 (isoShift M (g x)) ≤
      missingWeight M S + kernel 0 * ((B ×ˢ S) \ Pr).card

/-- **A1b.** The charging lemma (§1 property 1, §2 last paragraph): the coupled shifts
`v' = {σv − 16r}` give the two occurrences of a distance the same rounded weight, their
shares add to one by `share_add_share`, and `E w_{r_v(y) − r_v(t)} = W(y − t)`. -/
theorem charging (P : Allocation) : Charging P := by
  sorry

/-- The statement of the missing-energy lemma for the kernel (1). -/
def MissingEnergy : Prop :=
  ∀ {M : ℕ} {S : Finset ℕ} (_hM : 0 < M) (_hS : S ⊆ host M) (_hsid : IsSidon (S : Set ℕ)),
    2 * missingWeight M S + ∑ a ∈ S, ∑ a' ∈ S, kernel (coord M a - coord M a') ≤
      (M : ℝ) / 32 + S.card * kernel 0

/-- **A2** (starter). The display before (3): from the accepted
`Erdos530Gap78.missing_energy_of_kernel` and the right-endpoint sum of the eight tents. -/
theorem missing_energy : MissingEnergy := by
  sorry

/-- The grid inequality (6) for the table `P`: every nonnegative node mass of total at
least `31 − 10⁻⁵`, every outsider node `i` and every integer isometry `g` with `g(i)` in the
host. The note certifies `32 + 1/250`; the cover needs only `32 + 2/1000` (its error is
`1024·W(0)·367/2^30 < 0.001465`). The exhaustive replay `verify_k3_all32.log` finds the
least certified value `32.025136`, so a compact certificate has a slack of `0.023`. -/
def GridLower (P : Allocation) : Prop :=
  ∀ (u : ℤ → ℝ), (∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ u j) →
    31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 512, u j →
    ∀ i ∈ Icc (0 : ℤ) 512, ∀ g : Bool × ℤ, iso g i ∈ Icc (0 : ℤ) 512 →
      32 + 2 / 1000 <
        ∑ j ∈ Icc (0 : ℤ) 512, ∑ j' ∈ Icc (0 : ℤ) 512, u j * u j' * gridWeight (j - j') +
          2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 512, u j * nodeScore P i g j

/-- **A3b.** The `R = 32` certificate of §3 for the published table
(`upper-smaller-k3/allocations-32.json`), brought into Lean by `decide +kernel` on a
compact witness format (briefs A3b-0 … A3b-4 of `PLAN.md`). -/
theorem grid_lower : ∃ P : Allocation, GridLower P := by
  sorry

/-- The statement of the seed lower bound (2), with `1/250` weakened to `2/1000`. -/
def SeedLower (P : Allocation) : Prop :=
  ∀ {ι : Type} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (_hw : 0 ≤ w)
    (_hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) (_hmass : 31 - 1 / 10 ^ 5 ≤ S.card * w)
    {t : ℝ} (_ht : t ∈ Set.Ioo (0 : ℝ) 32) (neg : Bool) (r : ℝ)
    (_hgt : isoR neg r t ∈ Set.Icc (0 : ℝ) 32),
    32 + 2 / 1000 <
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S, score P t (y a) neg r

/-- **A3a + A3c.** §2–§3: for each shift the rounded masses satisfy the grid inequality;
the grid energy has expectation `E_W(ν)` (knots on the mesh) and the rounded score has
expectation `score` by definition. -/
theorem seed_lower_of_grid {P : Allocation} (hgrid : GridLower P) : SeedLower P := by
  sorry

/-- The conclusion of Theorem 1 of the note at `R = 32`: the two-stage cover with members
of size at most `(1 + Kτ)m`, `K = 5.998`, and the count of the 102/103 cover. -/
def Cover75 : Prop :=
  ∀ {M : ℕ}, (2 : ℝ) ^ 240 ≤ Real.sqrt M →
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (coverLog M tau + recordLog (Real.sqrt M)) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + K * tau) * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C

/-- **A4.** §1: the outsider bound `|U ∖ S| < (s + ε)τm` from (3) against (2), then
`Erdos530Gap103.cover_of_outsider_bound`. A copy of `Erdos530Gap78/Cover.lean` with
`W(0) = 2929/700`, the error `1024·W(0)·367/2^30 < 2/1000` and `s + ε − 1 + 32/m < K`. -/
theorem cover_of_inputs {P : Allocation} (hch : Charging P) (hen : MissingEnergy)
    (hlow : SeedLower P) : Cover75 := by
  sorry

/-- The `K = 5.998` cover, from the lemmas above. -/
theorem cover75 : Cover75 := by
  obtain ⟨P, hP⟩ := grid_lower
  exact cover_of_inputs (charging P) missing_energy (seed_lower_of_grid hP)

/- ## Stage 2: `74/75` for `N ≥ 2^720` -/

/-- `δ = 0.03596`. -/
def delta : unitInterval := ⟨3596 / 10 ^ 5, by constructor <;> norm_num⟩

/-- `η = 10⁻⁹`: the slack of the host size. -/
def eta : ℝ := 1 / 10 ^ 9

/-- The statement of the pair tail: `Erdos530Gap78.PairTail78` with the width `1 + Kτ`,
`K = 5.998`, and `δ = 0.03596`. -/
def PairTail75 : Prop :=
  ∀ {M : ℕ} (_hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M) {α n : ℕ}
    (_hα : (α : ℝ) ≤ (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M)
    (_hn : (n : ℝ) ≤ (1 + K * tau) * Real.sqrt M)
    (_hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
      (1 - lam) * Real.sqrt M ≤ α → (n : ℝ) < (1 + 96 * lam) * Real.sqrt M),
    let q := 1 - (delta : ℝ)
    let A := 1 - q + q * tilt
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
    Real.exp (coverLog M tau + recordLog (Real.sqrt M) + refinedLog (Real.sqrt M)) *
      (tilt ^ (-((seedSize M tau : ℝ) - 64 * Real.sqrt M ^ (27 / 32 : ℝ))) *
        (A ^ 2 / B) ^ α * (B / A) ^ n) < 1 / 4

/-- **B4′.** The pair tail at `m ≥ 2^360`: `Erdos530Gap78/Parameters.lean` with new
numerals (`upper-smaller-k3/tail75_check.py`: worst vertex plus counts `−6.6·10⁻⁹·m`). -/
theorem pair_tail_75 : PairTail75 := by
  sorry

/-- **B5′.** The assembly: `Erdos530Gap78/Assembly.lean` with the cover width `1 + Kτ`,
`δ = 0.03596`, `M = ⌊N/(1 − δ − η)⌋` and `(31/32)² < (1 − δ − η)(74/75)²`. -/
theorem visible_gap_75_720_of_parts (hcover : Cover75) (htail : IndepTail)
    (hcount : RefinedCount) (hleaf : RefinedLeaf) (hsize : GraphSize96) (hest : PairTail75)
    (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N := by
  sorry

/-- **Milestone.** `ℓ(N) < (74/75)·√N` for every `N ≥ 2^720`. -/
theorem visible_gap_75_720 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N :=
  fun N hN =>
    visible_gap_75_720_of_parts cover75 indepTail_holds @refined_count @refined_leaf
      graphSize96_holds pair_tail_75 N hN

/- ## Stage 3: the threshold `2^512` -/

/-- The normalised log count allowed for the three-pass outer cover at `m ≥ 2^256`
(`upper-smaller-k3/NOTES.md` §4 bounds the outer transcripts together with the refined pairs
and the factor `M + 1` by `1.4012·10⁻⁹`). -/
def outerRate : ℝ := 14012 / 10 ^ 13

/-- The conclusion of the three-pass cover of `upper-threshold-k7/NOTES.md` §1 with the last
pass tested at `t = s/32`, `s = 6.997` (`upper-smaller-k3/NOTES.md` §4): members of size at
most `a·m`, `a < 1.187406386 < 1 + Kτ`. -/
def Cover75At512 : Prop :=
  ∀ {M : ℕ}, (2 : ℝ) ^ 256 ≤ Real.sqrt M →
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (outerRate * Real.sqrt M) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + K * tau) * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C

/-- **C1–C6.** The three-pass cover: fingerprints, the heavy-map packing lemma and the
transcript count of `upper-threshold/NOTES.md` §§1–4 (not in Lean yet), with the final pass
closed by the same three inputs as `cover_of_inputs`. Split in `PLAN.md`. -/
theorem three_pass_cover {P : Allocation} (hch : Charging P) (hen : MissingEnergy)
    (hlow : SeedLower P) : Cover75At512 := by
  sorry

/-- The statement of the pair tail at `m ≥ 2^256` for the three-pass count. -/
def PairTail75At512 : Prop :=
  ∀ {M : ℕ} (_hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) {α n : ℕ}
    (_hα : (α : ℝ) ≤ (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M)
    (_hn : (n : ℝ) ≤ (1 + K * tau) * Real.sqrt M)
    (_hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
      (1 - lam) * Real.sqrt M ≤ α → (n : ℝ) < (1 + 96 * lam) * Real.sqrt M),
    let q := 1 - (delta : ℝ)
    let A := 1 - q + q * tilt
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
    Real.exp (outerRate * Real.sqrt M + refinedLog (Real.sqrt M)) *
      (tilt ^ (-((seedSize M tau : ℝ) - 64 * Real.sqrt M ^ (27 / 32 : ℝ))) *
        (A ^ 2 / B) ^ α * (B / A) ^ n) < 1 / 4

/-- **C7.** The pair tail at `m ≥ 2^256` (`tail75_check.py`, second table: worst vertex plus
`outerRate` plus the refined count is `−4.1·10⁻⁹·m`). -/
theorem pair_tail_75_512 : PairTail75At512 := by
  sorry

/-- **C8.** The assembly at `N ≥ 2^512`: as `visible_gap_75_720_of_parts`, with the host
bounds and the short-host probability at the smaller threshold. -/
theorem visible_gap_75_of_parts (hcover : Cover75At512) (htail : IndepTail)
    (hcount : RefinedCount) (hleaf : RefinedLeaf) (hsize : GraphSize96)
    (hest : PairTail75At512) (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N := by
  sorry

/-- The three-pass cover, from the lemmas above. -/
theorem cover75At512 : Cover75At512 := by
  obtain ⟨P, hP⟩ := grid_lower
  exact three_pass_cover (charging P) missing_energy (seed_lower_of_grid hP)

/-- **Target.** `ℓ(N) < (74/75)·√N` for every `N ≥ 2^512`. -/
theorem visible_gap_75 :
    ∀ N : ℕ, 2 ^ 512 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N :=
  fun N hN =>
    visible_gap_75_of_parts cover75At512 indepTail_holds @refined_count @refined_leaf
      graphSize96_holds pair_tail_75_512 N hN

end

end ErdosSwarm.Erdos530Gap75
