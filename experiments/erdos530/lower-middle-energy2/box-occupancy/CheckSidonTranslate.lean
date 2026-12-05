import ErdosSwarm

/-! # Root-import checks for translation overlaps and Sidon intersection variance -/

namespace CheckSidonTranslate

open Finset ErdosSwarm.Erdos530SidonTranslate
open scoped BigOperators Pointwise

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

example (A B : Finset G) : (univ.filter fun z : G => 0 < translateHits A B z) = A - B :=
  filter_pos_translateHits_eq_sub A B

example (A B : Finset G) :
    (univ.filter fun z : G => 0 < translateHits A B z).card ≤ A.card * B.card :=
  card_pos_translateHits_le A B

example (B : Finset G) : (univ.filter fun z : G => 0 < translateHits ∅ B z) = ∅ := by
  simp [filter_pos_translateHits_eq_sub]

example (A : Finset G) : (univ.filter fun z : G => 0 < translateHits A ∅ z) = ∅ := by
  simp [filter_pos_translateHits_eq_sub]

example (I T : Finset G) :
    (∑ z : G, ((I ∩ (z +ᵥ T)).card : ℝ)) / Fintype.card G =
      T.card * ((I.card : ℝ) / Fintype.card G) := by
  simpa only [Fintype.expect_eq_sum_div_card, translateHits] using expect_translateHits I T

-- Spell out the missing residues and count the ordered pairs with difference d.
example (I T : Finset G) (hT : IsSidon (T : Set G)) :
    let D := univ.filter fun d : G => d ≠ 0 ∧ d ∉ T - T
    let α := (I.card : ℝ) / Fintype.card G
    (𝔼 z : G, (((I ∩ (z +ᵥ T)).card : ℝ) - T.card * α) ^ 2) =
      (T.card - 1 : ℝ) * α * (1 - α) + D.card * α ^ 2 -
        (∑ d ∈ D, ((I.filter fun x => x - d ∈ I).card : ℝ)) / Fintype.card G := by
  have hD : missingDifferences T = univ.filter fun d : G => d ≠ 0 ∧ d ∉ T - T := by
    ext d
    simp [mem_missingDifferences]
  change translateVariance I T = _
  rw [translateVariance_eq I T hT, hD]
  simp only [translateHits_eq_card_filter_sub]

-- The template can be a function of the observed image.
example (select : Finset G → Finset G)
    (hsidon : ∀ I, IsSidon (select I : Set G))
    (hsq : ∀ I, Fintype.card G = (select I).card ^ 2) (I : Finset G) :
    (𝔼 z : G, ((translateHits I (select I) z : ℝ) -
      (select I).card * ((I.card : ℝ) / Fintype.card G)) ^ 2) ≤
        (((select I).card : ℝ) - 1) / 2 :=
  translateVariance_le_half_of_card_sq I (select I) (hsidon I) (hsq I)

example (I : Finset G) : translateVariance I ∅ = 0 := by
  simp [translateVariance, translateHits_eq_card_filter]

example (T : Finset G) : translateVariance ∅ T = 0 := by
  simp [translateVariance, translateHits_eq_card_filter]

private theorem variance_full (T : Finset G) : translateVariance univ T = 0 := by
  simp [translateVariance, translateHits_eq_card_filter]

end Group

example : (univ.filter fun z : ZMod 7 => 0 < translateHits {0, 1} {3, 4} z) = {3, 4, 5} := by
  decide +kernel

example (I T : Finset (ZMod 1)) : translateVariance I T = 0 := by
  have h : ∀ J : Finset (ZMod 1), J = ∅ ∨ J = univ := by decide +kernel
  rcases h I with rfl | rfl
  · simp [translateVariance, translateHits_eq_card_filter]
  · exact variance_full T

private def triple7 : Finset (ZMod 7) := {0, 1, 3}
private def triple8 : Finset (ZMod 8) := {0, 1, 3}
private def opposite8 : Finset (ZMod 8) := {0, 4}
private def pair4 : Finset (ZMod 4) := {0, 1}

example : translateVariance triple7 triple7 = 24 / 49 := by
  have hT : IsSidon (triple7 : Set (ZMod 7)) := by decide +kernel
  have hD : missingDifferences triple7 = ∅ := by decide +kernel
  rw [translateVariance_eq_of_missing_empty _ _ hT hD]
  norm_num [show triple7.card = 3 by decide +kernel, ZMod.card]

-- The missing residue 4 contributes zero for the triple and twice for {0,4}.
example : translateVariance triple8 triple8 = 39 / 64 ∧
    translateVariance opposite8 triple8 = 3 / 16 := by
  have hT : IsSidon (triple8 : Set (ZMod 8)) := by decide +kernel
  have hD : missingDifferences triple8 = {4} := by decide +kernel
  have h₀ : translateHits triple8 triple8 4 = 0 := by decide +kernel
  have h₂ : translateHits opposite8 opposite8 4 = 2 := by decide +kernel
  norm_num [translateVariance_eq _ _ hT, hD, h₀, h₂, ZMod.card,
    show triple8.card = 3 by decide +kernel, show opposite8.card = 2 by decide +kernel]

-- Equality in the square-order bound.
example : translateVariance pair4 pair4 = ((pair4.card : ℝ) - 1) / 2 := by
  have hT : IsSidon (pair4 : Set (ZMod 4)) := by decide +kernel
  have hD : missingDifferences pair4 = {2} := by decide +kernel
  have h₀ : translateHits pair4 pair4 2 = 0 := by decide +kernel
  norm_num [translateVariance_eq _ _ hT, hD, h₀, ZMod.card, show pair4.card = 2 by decide +kernel]

-- Translation of a ternary parabola gives the same 4/9 as the affine-slice count.
private abbrev Plane := ZMod 3 × ZMod 3
private def parabola : Finset Plane := {(0, 0), (1, 1), (2, 1)}
private def triangle : Finset Plane := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}

example : translateVariance triangle parabola = 4 / 9 := by
  have hT : IsSidon (parabola : Set Plane) := by decide +kernel
  have hD : missingDifferences parabola = {(0, 1), (0, 2)} := by decide +kernel
  have h₁ : translateHits triangle triangle (0, 1) = 4 := by decide +kernel
  have h₂ : translateHits triangle triangle (0, 2) = 4 := by decide +kernel
  norm_num [translateVariance_eq _ _ hT, hD, h₁, h₂, Fintype.card_prod, ZMod.card,
    show ((0, 1) : Plane) ≠ (0, 2) by decide +kernel,
    show triangle.card = 6 by decide +kernel, show parabola.card = 3 by decide +kernel]

#print axioms ErdosSwarm.Erdos530SidonTranslate.translateHits_eq_card_filter
#print axioms ErdosSwarm.Erdos530SidonTranslate.translateHits_eq_card_filter_sub
#print axioms ErdosSwarm.Erdos530SidonTranslate.filter_pos_translateHits_eq_sub
#print axioms ErdosSwarm.Erdos530SidonTranslate.card_pos_translateHits_le
#print axioms ErdosSwarm.Erdos530SidonTranslate.mem_missingDifferences
#print axioms ErdosSwarm.Erdos530SidonTranslate.expect_translateHits
#print axioms ErdosSwarm.Erdos530SidonTranslate.card_missingDifferences
#print axioms ErdosSwarm.Erdos530SidonTranslate.translateVariance_eq
#print axioms ErdosSwarm.Erdos530SidonTranslate.translateVariance_compl
#print axioms ErdosSwarm.Erdos530SidonTranslate.translateVariance_le
#print axioms ErdosSwarm.Erdos530SidonTranslate.translateVariance_eq_of_missing_empty
#print axioms ErdosSwarm.Erdos530SidonTranslate.translateVariance_le_half_of_card_sq

end CheckSidonTranslate
