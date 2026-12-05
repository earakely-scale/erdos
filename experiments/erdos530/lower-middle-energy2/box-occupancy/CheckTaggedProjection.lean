import ErdosSwarm

/-! # Root-import checks for the mixed and squared image-size moments -/

namespace CheckTaggedProjection

open Finset ErdosSwarm.Erdos530Bonferroni ErdosSwarm.Erdos530TaggedProjection
  ErdosSwarm.Erdos530DigitTuple
open scoped BigOperators

section Mixed

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [DecidableEq F] [DecidableEq V] [DecidableEq W] [Fintype W]
  [Fintype (V →ₗ[F] W)] [Fintype (F × V →ₗ[F] W)]

example (A B : Finset V) :
    meanImageSize F W (A.image (Prod.mk (0 : F)) ∪ B.image (Prod.mk (1 : F))) =
      meanImageSize F W A + meanImageSize F W B -
        ((∑ L : V →ₗ[F] W, ((A.image L).card : ℝ) * (B.image L).card) /
          Fintype.card (V →ₗ[F] W)) / Fintype.card W := by
  have hs : A.image (Prod.mk (0 : F)) ∪ B.image (Prod.mk (1 : F)) = taggedSet F A B := by
    ext z
    simp [taggedSet]
  rw [hs, meanImageSize_taggedSet, Fintype.expect_eq_sum_div_card]

example (A : Finset V) : meanImageSize F W (taggedSet F A ∅) = meanImageSize F W A := by
  rw [meanImageSize_taggedSet]
  simp [meanImageSize]

end Mixed

section Digits

variable {r p : ℕ} [Fact p.Prime]
  [Fintype ((Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)]
  [Fintype ((Fin (r + 1) → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p)]

example (X Y : Finset (Fin r → Fin 8)) : (taggedRows X Y).card = X.card + Y.card :=
  card_taggedRows X Y

example (X : Finset (Fin r → Fin 8)) :
    (𝔼 L : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p,
      (1 - (((X.image (modRow p)).image L).card : ℝ) / (p : ℝ) ^ 2) ^ 2) =
      1 - meanImageSize (ZMod p) (ZMod p × ZMod p) ((taggedRows X X).image (modRow p)) /
        (p : ℝ) ^ 2 :=
  expect_sq_emptyFraction X

end Digits

private abbrev K := ZMod 3
private abbrev Plane := K × K

private def sample : Finset Plane := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}

private def mapsByColumns : (Plane × Plane) ≃ (Plane →ₗ[K] Plane) :=
  let e := (LinearMap.ringLmapEquivSelf K K Plane).symm.toEquiv
  (e.prodCongr e).trans (LinearMap.coprodEquiv K).toEquiv

private def extendedByColumns : (Plane × Plane × Plane) ≃ (K × Plane →ₗ[K] Plane) :=
  (((LinearMap.ringLmapEquivSelf K K Plane).symm.toEquiv).prodCongr mapsByColumns).trans
    (LinearMap.coprodEquiv K).toEquiv

private instance : Fintype (Plane →ₗ[K] Plane) := Fintype.ofEquiv _ mapsByColumns
private instance : Fintype (K × Plane →ₗ[K] Plane) := Fintype.ofEquiv _ extendedByColumns

private theorem card_columns : Fintype.card (Plane × Plane) = 81 := by
  norm_num [Fintype.card_prod, ZMod.card]

private theorem mean_by_columns (A : Finset Plane) :
    meanImageSize K Plane A = ((∑ ab : Plane × Plane, (A.image (mapsByColumns ab)).card : ℕ) : ℝ) / 81 := by
  rw [meanImageSize, ← mapsByColumns.sum_comp, ← Nat.cast_sum,
    ← Fintype.card_congr mapsByColumns, card_columns, Nat.cast_ofNat]

private theorem product_by_columns (A B : Finset Plane) :
    (𝔼 L : Plane →ₗ[K] Plane, ((A.image L).card : ℝ) * (B.image L).card) =
      ((∑ ab : Plane × Plane, (A.image (mapsByColumns ab)).card * (B.image (mapsByColumns ab)).card : ℕ) : ℝ)
        / 81 := by
  rw [Fintype.expect_eq_sum_div_card, ← mapsByColumns.sum_comp,
    ← Fintype.card_congr mapsByColumns, card_columns]
  simp only [Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul]

-- Compute the first and second moments directly from the two matrix columns.
private theorem sample_moments :
    meanImageSize K Plane sample = 385 / 81 ∧
    (𝔼 L : Plane →ₗ[K] Plane, ((sample.image L).card : ℝ) ^ 2) = 2017 / 81 := by
  have h₁ : (∑ ab : Plane × Plane, (sample.image (mapsByColumns ab)).card) = 385 := by
    change (∑ ab : Plane × Plane, (sample.image (fun v => v.1 • ab.1 + v.2 • ab.2)).card) = 385
    decide +kernel
  have h₂ : (∑ ab : Plane × Plane, (sample.image (mapsByColumns ab)).card ^ 2) = 2017 := by
    change (∑ ab : Plane × Plane, (sample.image (fun v => v.1 • ab.1 + v.2 • ab.2)).card ^ 2) = 2017
    decide +kernel
  constructor
  · rw [mean_by_columns, h₁]
    norm_num
  · simp only [sq] at h₂ ⊢
    rw [product_by_columns, h₂]
    norm_num

-- The maps on the tagged sample have a third column. The independent Python
-- check in check_poisson.py enumerates all 729 of these matrices directly.
example : meanImageSize K Plane (taggedSet K sample sample) = 4913 / 729 := by
  have h := expect_sq_card_image K Plane sample
  rw [sample_moments.1, sample_moments.2] at h
  norm_num [Fintype.card_prod, ZMod.card] at h
  linarith

-- Each sample has a point outside their two-point intersection. The product
-- total uses one common pair of columns for both images.
private def triangle : Finset Plane := {(0, 0), (1, 0), (0, 1)}
private def line : Finset Plane := {(0, 0), (1, 0), (2, 0)}

example : (triangle ∩ line).card = 2 ∧ triangle.card = 3 ∧ line.card = 3 := by decide

example : meanImageSize K Plane (taggedSet K triangle line) = 3361 / 729 := by
  have totals :
      (∑ ab : Plane × Plane, (triangle.image (mapsByColumns ab)).card) = 217 ∧
      (∑ ab : Plane × Plane, (line.image (mapsByColumns ab)).card) = 225 ∧
      (∑ ab : Plane × Plane, (triangle.image (mapsByColumns ab)).card *
        (line.image (mapsByColumns ab)).card) = 617 := by decide +kernel
  rw [meanImageSize_taggedSet, mean_by_columns, mean_by_columns, product_by_columns,
    totals.1, totals.2.1, totals.2.2]
  norm_num [Fintype.card_prod, ZMod.card]

#print axioms ErdosSwarm.Erdos530TaggedProjection.sum_card_inter_translate
#print axioms ErdosSwarm.Erdos530TaggedProjection.expect_card_union_translate
#print axioms ErdosSwarm.Erdos530TaggedProjection.meanImageSize_taggedSet
#print axioms ErdosSwarm.Erdos530TaggedProjection.expect_sq_card_image
#print axioms ErdosSwarm.Erdos530TaggedProjection.card_taggedRows
#print axioms ErdosSwarm.Erdos530TaggedProjection.meanImageSize_taggedRows
#print axioms ErdosSwarm.Erdos530TaggedProjection.expect_sq_emptyFraction

end CheckTaggedProjection
