import ErdosSwarm

/-!
# The statements of the fixed-level route, checked against `import ErdosSwarm`

The statements F1–F5 of `experiments/erdos530/upper-fixed-level/NOTES.md`, §6, as they were
written before their proofs, each as an `example` closed by the theorem of the same name:
F1, F3, F4 and `OutsiderBound48` from `ErdosSwarm/Erdos530Gap75/FixedLevel.lean`, F2 and F5
from `ErdosSwarm/Erdos530Gap75/FixedCover.lean`. The last two examples are the exports of
`ErdosSwarm/Erdos530Gap75/Main512.lean`. This file proves nothing new; it is outside the
Lake roots and is not built by `scripts/check.sh`. Run it after `lake build` with

    lake env lean experiments/erdos530/upper-fixed-level/Statements.lean

Expected output: the five `#print axioms` lines, each with `propext`, `Classical.choice`
and `Quot.sound` only; no warning and no error.
-/

namespace ErdosSwarm.Erdos530Gap75.FixedLevel.Statements

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (tau iso adjacentPairs edgeFreeQuadruples)

set_option exponentiation.threshold 1024

/-- **F1.** The incidence lemma at the square-root scale (NOTES §2 step 4, §3): the heavy
threshold is `1000·√m`, the exceptional set has at most `m/4000000` points and the discard
count is that of `Erdos530Gap103.discard` with `|S| ≤ m`, `|B| ≤ m/3`. No lower bound on `m`
and no hypothesis on the graph beyond the independence of `S`. -/
example {M : ℕ} {U S B₀ : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hsid : IsSidon (S : Set ℕ)) (hind : G.IsIndepSet (S : Set ℕ))
    (hle : (S.card : ℝ) ≤ Real.sqrt M)
    (hB₀ : B₀ ⊆ U \ S) (hb₀ : (B₀.card : ℝ) ≤ Real.sqrt M / 3) :
    ∃ Z ⊆ B₀, (Z.card : ℝ) ≤ Real.sqrt M / 4000000 ∧
      ∀ B ⊆ B₀ \ Z, ∃ (P : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), P ⊆ B ×ˢ S ∧
        (((B ×ˢ S) \ P).card : ℝ) ≤
          (13 / 2 + 2000 * Real.sqrt (Real.sqrt M)) * (adjacentPairs G U).card +
            48 * (edgeFreeQuadruples G U).card +
            2 * (Real.sqrt M * Real.sqrt (Real.sqrt M)) + 2 / 3 * Real.sqrt M ∧
        (∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs) ∧
        ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
          ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
            (p'.1 : ℤ) = iso (g p.1) p.2 ∧ (p'.2 : ℤ) = iso (g p.1) p.1 :=
  incidence_sqrt hSU hsid hind hle hB₀ hb₀

/-- The outsider estimate on the live set of a level-`2^48` refinement of a container with
at most `5m` points (the analogue of `Erdos530Gap103.OutsiderBound`), as first stated. -/
example (M : ℕ) (b : ℝ) : OutsiderBound48 M b ↔
    ∀ {U S : Finset ℕ} {G : SimpleGraph ℕ}, U ⊆ host M → S ⊆ U →
      IsSidon (S : Set ℕ) → G.IsIndepSet (S : Set ℕ) →
      ((adjacentPairs G U).card : ℝ) ≤ 5 * 2 ^ 48 * Real.sqrt M →
      ((edgeFreeQuadruples G U).card : ℝ) ≤ 5 / 4 * (2 ^ 144 + 8 * 2 ^ 96) * Real.sqrt M →
      (S.card : ℝ) ≤ Real.sqrt M →
      (1 - tau - 90 / 2 ^ 48) * Real.sqrt M ≤ S.card →
      ((U \ S).card : ℝ) < b :=
  Iff.rfl

/-- **F2.** The outsider bound (NOTES §2 step 4): `few_outsiders_of_inputs` of `Cover.lean`
with F1 in place of `Erdos530Gap103.incidence`; arithmetic (N1), (N2), (N4), (N6), (N7). -/
example {A : Allocation} (hcharge : Charging A) (henergy : MissingEnergy)
    (hlow : SeedLower A) {M : ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    OutsiderBound48 M ((sCoef + eps) * tau * Real.sqrt M) :=
  few_outsiders_fixed hcharge henergy hlow hm

/-- **F3.** `Erdos530Gap103.cover_of_outsider_bound` at the level `2^48` (NOTES §2 steps 1–3
and 5): the same proof with `fixed_card_le_of_level` and `leaf_count_of_level` at
`ρ = 18/2^48` in place of the level-`⌈m^(1/8)⌉` bounds. -/
example {M : ℕ} {b width : ℝ} (outsiders : OutsiderBound48 M b)
    (hwidth : (1 - tau) * Real.sqrt M + 1 + b ≤ width)
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (coverLog M tau +
        18 / 2 ^ 48 * (5 * Real.sqrt M) * (1 - Real.log (18 / 2 ^ 48))) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ width) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C :=
  cover_of_outsider_bound48 outsiders hwidth hm

/-- **F4.** The count (NOTES (N9)): the fingerprints and the recorded sets together cost
less than `outerRate` per `m`, for every `m ≥ 2^256`. -/
example {M : ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    coverLog M tau + 18 / 2 ^ 48 * (5 * Real.sqrt M) * (1 - Real.log (18 / 2 ^ 48)) ≤
      outerRate * Real.sqrt M :=
  fixed_count_le hm

/-- **F5.** The `Cover75At512` conclusion of Theorem 1 of the note, with the statement that
`Plan.lean`'s `three_pass_cover` had. -/
example {P : Allocation} (hch : Charging P) (hen : MissingEnergy)
    (hlow : SeedLower P) : Cover75At512 :=
  fixed_level_cover hch hen hlow

/-- The `Cover75At512` conclusion of Theorem 1 for the certified allocation: the cover at
`√M ≥ 2^256`. -/
example : ErdosSwarm.Erdos530Gap75.Cover75At512 := ErdosSwarm.Erdos530Gap75.cover75At512

/-- The 74/75 bound at `N ≥ 2^512`. -/
example : ∀ N : ℕ, 2 ^ 512 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N :=
  ErdosSwarm.Erdos530Gap75.visible_gap_75

end ErdosSwarm.Erdos530Gap75.FixedLevel.Statements

#print axioms ErdosSwarm.Erdos530Gap75.FixedLevel.incidence_sqrt
#print axioms ErdosSwarm.Erdos530Gap75.FixedLevel.cover_of_outsider_bound48
#print axioms ErdosSwarm.Erdos530Gap75.FixedLevel.fixed_level_cover
#print axioms ErdosSwarm.Erdos530Gap75.cover75At512
#print axioms ErdosSwarm.Erdos530Gap75.visible_gap_75
