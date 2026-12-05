import ErdosSwarm

/-! # Root-import checks for affine projections into a prescribed target set -/

namespace CheckAffineMask

open Finset ErdosSwarm.Erdos530AffineMask ErdosSwarm.Erdos530RankMoments
open scoped BigOperators

section General

open scoped Classical

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [DecidableEq W] [Fintype W] [Fintype (V →ₗ[F] W)]

example {T : Finset V} (h : T.card = affineRank F T + 1) (g : T → W) :
    Fintype.card W ^ T.card *
      (univ.filter fun a : (V →ₗ[F] W) × W => ∀ x : T, a.1 x + a.2 = g x).card =
        Fintype.card ((V →ₗ[F] W) × W) := card_affine_assignment h g

example (T : Finset V) (hT : T.Nonempty) (B : Finset W) :
    ((univ.filter fun a : (V →ₗ[F] W) × W => ∀ x ∈ T, a.1 x + a.2 ∈ B).card : ℝ) /
      Fintype.card ((V →ₗ[F] W) × W) ≤ ((B.card : ℝ) / Fintype.card W) ^ (affineRank F T + 1) :=
  maskProbability_le_rank_pow hT B

example (T : Finset V) (h : T.card = affineRank F T + 1) (B : Finset W) :
    maskProbability F T B = ((B.card : ℝ) / Fintype.card W) ^ T.card :=
  maskProbability_eq_pow h B

example (X : Finset V) (B : Finset W) (j : ℕ) (hj : 0 < j) :
    let s := (B.card : ℝ) / Fintype.card W
    |(𝔼 a : (V →ₗ[F] W) × W, (((X.filter fun x => a.1 x + a.2 ∈ B).card.choose j : ℕ) : ℝ)) -
      (X.card.choose j : ℝ) * s ^ j| ≤
      ∑ d ∈ range (j - 1), (rankCount F X j d : ℝ) * s ^ (d + 1) :=
  abs_expect_choose_hitCount_sub_le X B hj

example (X : Finset V) (B : Finset W) :
    (𝔼 a : (V →ₗ[F] W) × W, (hitCount X B a : ℝ)) =
      X.card * ((B.card : ℝ) / Fintype.card W) := expect_hitCount X B

example (X : Finset V) (B : Finset W) :
    (𝔼 a : (V →ₗ[F] W) × W, ((hitCount X B a).choose 2 : ℝ)) =
      X.card.choose 2 * ((B.card : ℝ) / Fintype.card W) ^ 2 := expect_choose_two_hitCount X B

example (B : Finset W) :
    (𝔼 a : (V →ₗ[F] W) × W, (hitCount (∅ : Finset V) B a : ℝ)) = 0 := by
  rw [expect_hitCount]
  simp

example (X : Finset V) :
    (𝔼 a : (V →ₗ[F] W) × W, ((hitCount X (∅ : Finset W) a).choose 2 : ℝ)) = 0 := by
  rw [expect_choose_two_hitCount]
  simp

example (T : Finset V) : maskProbability F T (univ : Finset W) = 1 := by
  simp [maskProbability, Fintype.card_ne_zero]

example (B : Finset W) : maskProbability F (∅ : Finset V) B = 1 := by
  simp [maskProbability, Fintype.card_ne_zero]

example {T : Finset V} (hT : T.Nonempty) : maskProbability F T (∅ : Finset W) = 0 := by
  have h := maskProbability_le_rank_pow (F := F) hT (∅ : Finset W)
  exact le_antisymm (by simpa using h) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

example [Unique W] {T : Finset V} (hT : T.Nonempty) :
    maskProbability F T ({default} : Finset W) = 1 := by
  simp [maskProbability_singleton hT, Fintype.card_unique]

example (X : Finset V) (B : Finset W) {j : ℕ} (hj : X.card < j) :
    (𝔼 a : (V →ₗ[F] W) × W, ((hitCount X B a).choose j : ℝ)) = 0 := by
  rw [expect_choose_hitCount]
  simp [powersetCard_eq_empty.mpr hj]

end General

private abbrev BinaryPlane := ZMod 2 × ZMod 2

private noncomputable local instance : Fintype (BinaryPlane →ₗ[ZMod 2] BinaryPlane) :=
  FunLike.fintype _

example (X B : Finset BinaryPlane) (hX : X.card = 2) (hB : B.card = 2) :
    (𝔼 a : (BinaryPlane →ₗ[ZMod 2] BinaryPlane) × BinaryPlane, (hitCount X B a : ℝ)) = 1 ∧
      (𝔼 a : (BinaryPlane →ₗ[ZMod 2] BinaryPlane) × BinaryPlane, ((hitCount X B a).choose 2 : ℝ)) =
        1 / 4 := by
  rw [expect_hitCount, expect_choose_two_hitCount, hX, hB]
  norm_num [BinaryPlane, Fintype.card_prod, ZMod.card]

private abbrev Pt := ZMod 3 × ZMod 3
private def affine (c : Pt × Pt × Pt) (x : Pt) : Pt :=
  (x.1 * c.1.1 + x.2 * c.2.1.1 + c.2.2.1,
   x.1 * c.1.2 + x.2 * c.2.1.2 + c.2.2.2)

private def line : Finset Pt := {(0, 0), (1, 0), (2, 0)}
private def triangle : Finset Pt := {(0, 0), (1, 0), (0, 1)}
private def squareMask : Finset Pt := {(0, 0), (1, 0), (0, 1), (1, 1)}
private def lineMask : Finset Pt := insert (0, 1) line

private def containmentCount (T B : Finset Pt) : ℕ :=
  (univ.filter fun c : Pt × Pt × Pt => T.image (affine c) ⊆ B).card

-- Every choice of the two column vectors and translation is counted once.
-- On the collinear triple, the two equal-size masks give opposite signed errors.
example : Fintype.card (Pt × Pt × Pt) = 729 := by decide +kernel
example : containmentCount line squareMask = 36 := by decide +kernel
example : containmentCount line lineMask = 90 := by decide +kernel
example : containmentCount triangle squareMask = 64 := by decide +kernel
example : containmentCount triangle lineMask = 64 := by decide +kernel

#print axioms ErdosSwarm.Erdos530AffineMask.card_affine_assignment
#print axioms ErdosSwarm.Erdos530AffineMask.maskProbability_singleton
#print axioms ErdosSwarm.Erdos530AffineMask.maskProbability_eq_pow
#print axioms ErdosSwarm.Erdos530AffineMask.maskProbability_anti
#print axioms ErdosSwarm.Erdos530AffineMask.maskProbability_le_rank_pow
#print axioms ErdosSwarm.Erdos530AffineMask.expect_choose_hitCount
#print axioms ErdosSwarm.Erdos530AffineMask.abs_expect_choose_hitCount_sub_le
#print axioms ErdosSwarm.Erdos530AffineMask.expect_hitCount
#print axioms ErdosSwarm.Erdos530AffineMask.expect_choose_two_hitCount

end CheckAffineMask
