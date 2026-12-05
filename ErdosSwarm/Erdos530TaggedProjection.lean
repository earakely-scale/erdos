import ErdosSwarm.Erdos530Bonferroni
import ErdosSwarm.Erdos530DigitTuple

/-!
# A second moment of image size from one extra coordinate

Place two samples in the slices with first coordinate zero and one. A uniform
linear map on the enlarged space acts on the second slice by a uniform
translation of the original map. Averaging the overlap gives the mixed
second moment of the two original image sizes. For equal samples this
computes the second moment from two mean image sizes.
-/

namespace ErdosSwarm.Erdos530TaggedProjection

open Finset Erdos530Bonferroni Erdos530DigitTuple
open scoped BigOperators

section Translates

variable {W : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]

/-- Each ordered pair in the two sets contributes to exactly one translated overlap. -/
theorem sum_card_inter_translate (S T : Finset W) :
    ∑ w : W, (S ∩ T.image (w + ·)).card = S.card * T.card := by
  classical
  have hinter (w : W) : S ∩ T.image (w + ·) = S.filter (fun x => x - w ∈ T) := by
    ext x
    simp only [mem_inter, mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      simpa using hy
    · intro h
      exact mem_image.mpr ⟨x - w, h, by abel⟩
  have hshift (x : W) : (∑ w : W, if x - w ∈ T then 1 else 0) = T.card := by
    change (∑ w : W, (fun y => if y ∈ T then 1 else 0) (Equiv.subLeft x w)) = T.card
    rw [(Equiv.subLeft x).sum_comp (fun y : W => if y ∈ T then (1 : ℕ) else 0)]
    simp
  simp_rw [hinter, card_filter]
  rw [sum_comm]
  simp [hshift]

/-- Mean union size under a uniform translation of the second set. -/
theorem expect_card_union_translate (S T : Finset W) :
    (𝔼 w : W, ((S ∪ T.image (w + ·)).card : ℝ)) =
      S.card + T.card - (S.card : ℝ) * T.card / Fintype.card W := by
  simp_rw [cast_card_union, card_image_of_injective _ (add_right_injective _)]
  rw [expect_sub_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    ← Nat.cast_sum, sum_card_inter_translate, Nat.cast_mul]

end Translates

section LinearMaps

variable (F : Type*) {V : Type*} (W : Type*) [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- Put the two samples on the zero and one slices of a new coordinate. -/
noncomputable def taggedSet (A B : Finset V) : Finset (F × V) := by
  classical
  exact A.image (Prod.mk 0) ∪ B.image (Prod.mk 1)

private def extensionEquiv : ((V →ₗ[F] W) × W) ≃ (F × V →ₗ[F] W) :=
  (Equiv.prodComm _ _).trans
    (((LinearMap.ringLmapEquivSelf F F W).symm.toEquiv.prodCongr (Equiv.refl _)).trans
      (LinearMap.coprodEquiv F).toEquiv)

variable [DecidableEq W]

private theorem image_taggedSet (A B : Finset V) (L : V →ₗ[F] W) (w : W) :
    (taggedSet F A B).image (extensionEquiv F W (L, w)) =
      A.image L ∪ (B.image L).image (w + ·) := by
  classical
  simp only [taggedSet, image_union, image_image]
  change A.image (fun v => (0 : F) • w + L v) ∪ B.image (fun v => (1 : F) • w + L v) = _
  simp [Function.comp_def]

variable [Fintype W] [Fintype (V →ₗ[F] W)] [Fintype (F × V →ₗ[F] W)]

/-- The mean on the tagged sample determines the mixed image-size moment.
Both expectations use all linear maps, with no rank restriction. -/
theorem meanImageSize_taggedSet (A B : Finset V) :
    meanImageSize F W (taggedSet F A B) =
      meanImageSize F W A + meanImageSize F W B -
        (𝔼 L : V →ₗ[F] W, ((A.image L).card : ℝ) * (B.image L).card) / Fintype.card W := by
  calc
    _ = 𝔼 z : (V →ₗ[F] W) × W, ((A.image z.1 ∪ (B.image z.1).image (z.2 + ·)).card : ℝ) := by
      rw [meanImageSize, ← Fintype.expect_eq_sum_div_card]
      symm
      apply Fintype.expect_equiv (extensionEquiv F W)
      rintro ⟨L, w⟩
      rw [image_taggedSet]
    _ = 𝔼 L : V →ₗ[F] W, 𝔼 w : W, ((A.image L ∪ (B.image L).image (w + ·)).card : ℝ) := by
      rw [← univ_product_univ, expect_product]
    _ = _ := by
      simp_rw [expect_card_union_translate]
      rw [expect_sub_distrib, expect_add_distrib, ← expect_div]
      simp only [meanImageSize, Fintype.expect_eq_sum_div_card]

/-- For two copies of one sample, solve the tagged mean formula for the second moment. -/
theorem expect_sq_card_image (A : Finset V) :
    (𝔼 L : V →ₗ[F] W, ((A.image L).card : ℝ) ^ 2) =
      Fintype.card W * (2 * meanImageSize F W A - meanImageSize F W (taggedSet F A A)) := by
  have h := meanImageSize_taggedSet F W A A
  have hq : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hq] at h
  linear_combination h

end LinearMaps

section DigitRows

/-- Prefix the first digit sample by zero and the second by one. -/
def taggedRows {r : ℕ} (X Y : Finset (Fin r → Fin 8)) : Finset (Fin (r + 1) → Fin 8) :=
  X.image (Fin.cons 0) ∪ Y.image (Fin.cons 1)

/-- A common row receives a different first coordinate in each slice. -/
theorem card_taggedRows {r : ℕ} (X Y : Finset (Fin r → Fin 8)) :
    (taggedRows X Y).card = X.card + Y.card := by
  rw [taggedRows, card_union_of_disjoint, card_image_of_injective _ (Fin.cons_right_injective _),
    card_image_of_injective _ (Fin.cons_right_injective _)]
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, h⟩ := mem_image.mp hy
  exact one_ne_zero (Fin.cons_inj.mp h).1

private theorem modRow_cons {r : ℕ} (p : ℕ) (d : Fin 8) (x : Fin r → Fin 8) :
    modRow p (Fin.cons d x) = Fin.cons (d.val : ZMod p) (modRow p x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [modRow]

private theorem meanImageSize_image_equiv {F V V' W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup V'] [Module F V'] [AddCommGroup W] [Module F W]
    [DecidableEq V'] [DecidableEq W] [Fintype (V →ₗ[F] W)] [Fintype (V' →ₗ[F] W)]
    (e : V ≃ₗ[F] V') (A : Finset V) :
    meanImageSize F W (A.image e) = meanImageSize F W A := by
  let changeDomain : (V →ₗ[F] W) ≃ₗ[F] (V' →ₗ[F] W) := e.arrowCongr (LinearEquiv.refl F W)
  simp only [meanImageSize, ← Fintype.expect_eq_sum_div_card]
  symm
  apply Fintype.expect_equiv changeDomain.toEquiv
  intro L
  have himage : (A.image e).image (changeDomain L) = A.image L := by
    rw [image_image]
    apply image_congr
    intro v _
    simp [changeDomain, LinearEquiv.arrowCongr_apply]
  exact congrArg (fun S : Finset W => (S.card : ℝ)) himage.symm

variable {r p : ℕ} [Fact p.Prime]
  [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)]
  [Fintype ((Fin (r + 1) → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)]

/-- Mixed image-size moment for the two digit samples, expressed by the same
mean image size used for plane projections of the eight-digit box. -/
theorem meanImageSize_taggedRows (X Y : Finset (Fin r → Fin 8)) :
    meanImageSize (ZMod p) (ZMod p × ZMod p) ((taggedRows X Y).image (modRow p)) =
      meanImageSize (ZMod p) (ZMod p × ZMod p) (X.image (modRow p)) +
      meanImageSize (ZMod p) (ZMod p × ZMod p) (Y.image (modRow p)) -
      (𝔼 L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p,
        (((X.image (modRow p)).image L).card : ℝ) * ((Y.image (modRow p)).image L).card) /
          (p : ℝ) ^ 2 := by
  classical
  let e := Fin.consLinearEquiv (ZMod p) (fun _ : Fin (r + 1) => ZMod p)
  let _ := Fintype.ofEquiv _ (extensionEquiv (ZMod p) (V := Fin r → ZMod p) (ZMod p × ZMod p))
  have htag : (taggedRows X Y).image (modRow p) =
      (taggedSet (ZMod p) (X.image (modRow p)) (Y.image (modRow p))).image e := by
    simp only [taggedRows, taggedSet, image_union, image_image]
    congr 1
    · apply image_congr
      intro x _
      change modRow p (Fin.cons 0 x) = Fin.cons 0 (modRow p x)
      simpa using modRow_cons p 0 x
    · apply image_congr
      intro x _
      change modRow p (Fin.cons 1 x) = Fin.cons 1 (modRow p x)
      simpa using modRow_cons p 1 x
  rw [htag, meanImageSize_image_equiv, meanImageSize_taggedSet]
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The mean squared empty fraction equals the mean empty fraction after duplicating
the sample with a binary prefix. The formula includes the empty sample. -/
theorem expect_sq_emptyFraction (X : Finset (Fin r → Fin 8)) :
    (𝔼 L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p,
      (1 - (((X.image (modRow p)).image L).card : ℝ) / (p : ℝ) ^ 2) ^ 2) =
      1 - meanImageSize (ZMod p) (ZMod p × ZMod p) ((taggedRows X X).image (modRow p)) /
        (p : ℝ) ^ 2 := by
  let q := (p : ℝ) ^ 2
  let J (L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p) : ℝ :=
    ((X.image (modRow p)).image L).card
  change (𝔼 L, (1 - J L / q) ^ 2) = 1 - _ / q
  have hpoly (j : ℝ) : (1 - j / q) ^ 2 = 1 - (j + j - j * j / q) / q := by ring
  simp_rw [hpoly]
  rw [expect_sub_distrib, Fintype.expect_const, ← expect_div, expect_sub_distrib,
    expect_add_distrib, ← expect_div, meanImageSize_taggedRows]
  simp only [J, q, meanImageSize, Fintype.expect_eq_sum_div_card]

end DigitRows

end ErdosSwarm.Erdos530TaggedProjection
