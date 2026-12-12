import ErdosSwarm.Erdos530Gap93.Data

/-!
# Shared definitions for the 0.9295 row of Erdős #530 at 2^480

The row constants, the certificate properties and the cover, width and deletion
properties of `Plan.lean`, moved here unchanged so that the brief modules of `PLAN.md`
can state their results against them. Everything that does not depend on the row
constants (the kernel `W`, `localRow`, `rowCost`, `Shoulder`, the final rules) is
Gap93's and is imported from `Erdos530Gap93.Data`.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset MeasureTheory Filter ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap94 (Cover)
open ErdosSwarm.Erdos530Gap93 (Nodes rowCost Shoulder Thresholds leavesT FinalRules
  IncidencePacking GroupWindow sampleCost recordFrac capA capC survivors excess budgetLHS W
  localWeight)

noncomputable section

/- ## Row constants (`rows.py`, stride 2) -/

def delta : unitInterval := ⟨97951 / 720000, by constructor <;> norm_num⟩
def q : ℝ := 1 - (delta : ℝ)
def eta : ℝ := 2 / 10 ^ 7
def gamma : ℝ := 2 / 10 ^ 6
def kappa : ℝ := q + gamma
def beta : ℝ := 2721 / 10000
def rho : ℝ := 1 / 240
def xi : ℝ := 1 / 1024
def firstLevel : ℕ := 17 * 2 ^ 64
def lastLevel : ℕ := 2 ^ 44
/-- The coefficient of the finite statement. -/
def coeff : ℝ := 929495 / 1000000

abbrev m (M : ℕ) : ℝ := Real.sqrt M
def LargeHost (M : ℕ) : Prop := (2 : ℝ) ^ 240 ≤ m M
def target (M : ℕ) : ℕ := seedSize M (1 - kappa)
/-- `f₁ = 18·193/L₁`, as in Gap93 (Gap103's record lemmas need `18 ≤ ρ L₁`). -/
def firstFrac : ℝ := 18 * 193 / firstLevel
/-- `f_l` of threshold Lemma 5 (4) at `l = 17/20`; Gap93's `finalFrac` at the new `L`. -/
def finalFrac : ℝ := recordFrac capA (17 / 20) lastLevel

/- ## The energy certificate at the four-fifths gain -/

def RowOK (n i s : ℕ) (c : Nodes n → ℝ) : Prop := rowCost n i s c ≤ n - 240 * beta

/-- Gap93's `BaseRows` at `β = 2721/10000`, every even length `n ≥ 300`, and the capped
centers (right arm `768`) at every length. -/
def BaseRows : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ 768 → 300 ≤ a + b → (2 ∣ a + b ∨ b = 768) → ∀ s ≤ a + b,
    ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
      (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c)

/-- The edge shifts `s ≤ 327` or `s > n - 327` of `BaseRows`, as in Gap93's `EdgeRows`. -/
def EdgeRows : Prop :=
  ∀ a b : ℕ, a ≤ b → b ≤ 768 → 300 ≤ a + b → (2 ∣ a + b ∨ b = 768) → ∀ s ≤ a + b,
    (s ≤ 327 ∨ a + b < s + 327) →
    ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
      (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c)

def AllRows : Prop :=
  ∀ n i s : ℕ, 300 ≤ n → 2 ∣ n → 2 * i ≤ n → s ≤ n → ∃ c : Nodes n → ℝ, RowOK n i s c

/-- (5) at the even radii `R = n/240 ≥ 5/4` with gain `β = 2721/10000`. -/
def ContinuousLower : Prop :=
  ∀ n : ℕ, 300 ≤ n → 2 ∣ n → let R := (n : ℝ) / 240
    ∀ y ∈ Set.Icc (0 : ℝ) R, ∀ (neg : Bool) (c : ℝ),
      Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) R → ∀ (S : Finset ℕ) (z mass : ℕ → ℝ),
      (∀ j ∈ S, z j ∈ Set.Icc 0 R) → (∀ j ∈ S, 0 ≤ mass j) →
      2 * (∑ j ∈ S, mass j) - R + beta ≤
        (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * W (z j - z k)) +
          ∑ j ∈ S, mass j * localWeight R neg c y (z j)

/-- Gap93's `TransferBudget` (E1′) at the even radii `R = n/240`, `n ≥ 300`. -/
def TransferBudget : Prop :=
  ∀ {M n : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ},
    0 < M → 300 ≤ n → 2 ∣ n → let R := (n : ℝ) / 240
    S ⊆ host M → B ⊆ host M → Disjoint B S → Erdos530Gap94.Matched S B A g →
    budgetLHS M R S B g ≤
      R + W 0 * R ^ 2 * (S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) / M

/- ## Cover, width and deletion at `m₀ = 2^240` (copies of Gap93's `Data.lean`) -/

def FirstLeafSize : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C I : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 193 * m M →
    I ⊆ C → IsSidon (I : Set ℕ) → target M ≤ I.card →
    let P := (follow C firstLevel I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < capA * m M

def OuterCover : Prop :=
  ∀ {M : ℕ}, LargeHost M →
    Cover M (target M) (capA * m M)
      (sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)))

def FiniteWidth : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ capA * m M →
    ∀ P ∈ leavesT C (Thresholds.final lastLevel),
      let a : ℝ := (P.graph.induce (P.live : Set ℕ)).indepNum
      target M ≤ P.fixed.card + a →
        a + (delta : ℝ) * ((P.live.card : ℝ) - a) < (1 + eta) * m M

/-- Tilt and separating rate. In exact rationals the row's normalized count is below
`2.77·10⁻¹²` (`rows.py`), and in 60-digit decimals the tilt exponent
`(κ - f) log y - (1 + η) log(1 + q(y - 1))` at `y = 1 + 1/64000` is `1.42026·10⁻¹¹`
(the optimum `y ≈ 1 + 1/64326`). T1 and T2 separate them with `rate = 10⁻¹¹`. -/
def tilt : ℝ := 1 + 1 / 64000
def rate : ℝ := 1 / 10 ^ 11

def finalCost (M : ℕ) : ℝ := finalFrac * m M * (1 + Real.log (capA / finalFrac))

def LeafTail : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {U : Finset ℕ}, U ⊆ host M → ∀ G : SimpleGraph ℕ,
    let a : ℝ := (G.induce (U : Set ℕ)).indepNum
    a + (delta : ℝ) * ((U.card : ℝ) - a) ≤ (1 + eta) * m M →
    (deletionLaw (host M) delta).real
      {ω | (kappa - finalFrac) * m M ≤
        ((G.induce ((U \ deleted (host M) ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-rate * m M)

def host9295 (N : ℕ) : ℕ := ⌊(N : ℝ) / q⌋₊

end

end ErdosSwarm.Erdos530Gap9295
