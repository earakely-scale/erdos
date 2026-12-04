import ErdosSwarm.Erdos530Gap78.Data
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared definitions for the 74/75 upper-bound plan in Erdős #530

The kernel, allocation table and scores come from §§1–3 of
`experiments/erdos530/upper-smaller-k3/NOTES.md`. The cover and tail statements
give the inputs for the bounds at `N ≥ 2^720` and `N ≥ 2^512`.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (tau recordLog coord iso isoR)
open ErdosSwarm.Erdos530Gap78 (refinedLog tilt)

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

theorem kernel_zero : kernel 0 = 2929 / 700 := by
  norm_num [kernel, tent]

theorem kernel_neg (y : ℝ) : kernel (-y) = kernel y := by
  simp [kernel, tent]

theorem kernel_nonneg (y : ℝ) : 0 ≤ kernel y := by
  unfold kernel tent
  positivity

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

/-- The statement of the missing-energy lemma for the kernel (1). -/
def MissingEnergy : Prop :=
  ∀ {M : ℕ} {S : Finset ℕ} (_hM : 0 < M) (_hS : S ⊆ host M) (_hsid : IsSidon (S : Set ℕ)),
    2 * missingWeight M S + ∑ a ∈ S, ∑ a' ∈ S, kernel (coord M a - coord M a') ≤
      (M : ℝ) / 32 + S.card * kernel 0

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

/-- The statement of the seed lower bound (2), with `1/250` weakened to `2/1000`. -/
def SeedLower (P : Allocation) : Prop :=
  ∀ {ι : Type} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (_hw : 0 ≤ w)
    (_hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) (_hmass : 31 - 1 / 10 ^ 5 ≤ S.card * w)
    {t : ℝ} (_ht : t ∈ Set.Ioo (0 : ℝ) 32) (neg : Bool) (r : ℝ)
    (_hgt : isoR neg r t ∈ Set.Icc (0 : ℝ) 32),
    32 + 2 / 1000 <
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S, score P t (y a) neg r

/-- The conclusion of Theorem 1 of the note at `R = 32`: the two-stage cover with members
of size at most `(1 + Kτ)m`, `K = 5.998`, and the count of the 102/103 cover. -/
def Cover75 : Prop :=
  ∀ {M : ℕ}, (2 : ℝ) ^ 240 ≤ Real.sqrt M →
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (coverLog M tau + recordLog (Real.sqrt M)) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + K * tau) * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C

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

end

end ErdosSwarm.Erdos530Gap75
