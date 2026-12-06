import ErdosSwarm.Erdos530SidonTranslate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Occupied cells of a binary linear projection

A suitable linear map to a space of size `m` occupies at least
`m * (1 - exp (-|X| / m))` cells. If the target dimension is smaller,
each step can reduce the fraction of missing cells to at most its square.
The two missing slices have mean translated intersection given by
`Erdos530SidonTranslate.expect_translateHits`. This proves both bounds of Theorem 1 in
`experiments/erdos530/lower-middle-energy2/binary-projection/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530BinaryProjection

open Finset Erdos530SidonTranslate
open scoped BigOperators

local notation "𝔽₂" => ZMod 2

private noncomputable def missingFraction {V : Type*} [Fintype V] (X : Finset V) : ℝ :=
  1 - (X.card : ℝ) / Fintype.card V

private theorem missingFraction_eq_compl {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (X : Finset V) : missingFraction X = (Xᶜ.card : ℝ) / Fintype.card V := by
  rw [missingFraction, one_sub_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    card_compl, Nat.cast_sub (card_le_univ X)]

private theorem missingFraction_nonneg {V : Type*} [Fintype V] [Nonempty V] (X : Finset V) :
    0 ≤ missingFraction X := by
  classical
  rw [missingFraction_eq_compl]
  positivity

private theorem missingFraction_image_equiv {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    [AddCommGroup W] [Module 𝔽₂ W] [Fintype V] [Fintype W] [DecidableEq W]
    (e : V ≃ₗ[𝔽₂] W) (X : Finset V) :
    missingFraction (X.image e) = missingFraction X := by
  rw [missingFraction, missingFraction, card_image_of_injective _ e.injective,
    Fintype.card_congr e.toEquiv]

section Shear

variable {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]

/-- Forget the binary coordinate after translating its one-slice by `z`. -/
def shear (z : U) : U × ZMod 2 →ₗ[ZMod 2] U :=
  LinearMap.fst 𝔽₂ U 𝔽₂ + (LinearMap.snd 𝔽₂ U 𝔽₂).smulRight z

private theorem shear_surjective (z : U) : Function.Surjective (shear z) := by
  intro x
  exact ⟨(x, 0), by simp [shear]⟩

variable [Fintype U] [DecidableEq U]

/-- Points missing from the slice at binary coordinate `b`. -/
def missingSlice (X : Finset (U × 𝔽₂)) (b : 𝔽₂) : Finset U :=
  univ.filter fun x => (x, b) ∉ X

omit [AddCommGroup U] [Module 𝔽₂ U] in
private theorem card_missing_slices (X : Finset (U × 𝔽₂)) :
    (missingSlice X 0).card + (missingSlice X 1).card = Xᶜ.card := by
  have htwo : (univ : Finset 𝔽₂) = {0, 1} := by decide
  calc
    _ = ∑ b : 𝔽₂, (missingSlice X b).card := by simp [htwo, zero_ne_one]
    _ = ∑ b : 𝔽₂, ∑ x : U, if (x, b) ∉ X then 1 else 0 := by
      simp only [missingSlice, sum_boole, Nat.cast_id]
    _ = ∑ p : U × 𝔽₂, if p ∉ X then 1 else 0 := by rw [Fintype.sum_prod_type, sum_comm]
    _ = _ := by
      simp only [sum_boole, Nat.cast_id]
      apply congrArg Finset.card
      ext x
      simp

omit [Fintype U] in
private theorem mem_image_shear (X : Finset (U × 𝔽₂)) (z x : U) :
    x ∈ X.image (shear z) ↔ (x, 0) ∈ X ∨ (x - z, 1) ∈ X := by
  constructor
  · intro h
    obtain ⟨⟨y, b⟩, hy, rfl⟩ := mem_image.mp h
    have hb : ∀ b : 𝔽₂, b = 0 ∨ b = 1 := by decide
    rcases hb b with rfl | rfl
    · left
      simpa [shear] using hy
    · right
      simpa [shear] using hy
  · rintro (h | h)
    · exact mem_image.mpr ⟨(x, 0), h, by simp [shear]⟩
    · exact mem_image.mpr ⟨(x - z, 1), h, by simp [shear]⟩

private theorem shear_compl_card (X : Finset (U × 𝔽₂)) (z : U) :
    (X.image (shear z))ᶜ.card = translateHits (missingSlice X 0) (missingSlice X 1) z := by
  rw [translateHits_eq_card_filter_sub]
  apply congrArg Finset.card
  ext x
  simp only [mem_compl, mem_image_shear, not_or, missingSlice, mem_filter, mem_univ, true_and]

/-- The average number of missed cells is the product of the two missing slice sizes
divided by the number of translations. -/
theorem expect_shear_missing (X : Finset (U × ZMod 2)) :
    (𝔼 z : U, ((X.image (shear z))ᶜ.card : ℝ)) =
      (missingSlice X 1).card * ((missingSlice X 0).card / (Fintype.card U : ℝ)) := by
  simp only [shear_compl_card]
  exact expect_translateHits _ _

/-- Counting the missed cells over all shears counts all ordered pairs from the two
missing slices. -/
theorem sum_card_missing_shear (X : Finset (U × ZMod 2)) :
    (∑ z : U, (X.image (shear z))ᶜ.card) = (missingSlice X 0).card * (missingSlice X 1).card := by
  have h := expect_shear_missing X
  rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc,
    div_left_inj' (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ← Nat.cast_sum] at h
  exact_mod_cast h.trans (mul_comm _ _)

/-- Some surjective shear misses at most the square of the original missing fraction. -/
theorem exists_shear (X : Finset (U × ZMod 2)) :
    ∃ z : U, Function.Surjective (shear z) ∧
      1 - ((X.image (shear z)).card : ℝ) / Fintype.card U ≤
        (1 - (X.card : ℝ) / Fintype.card (U × ZMod 2)) ^ 2 := by
  obtain ⟨z, _, hz⟩ := exists_le_of_expect_le univ_nonempty (expect_shear_missing X).le
  refine ⟨z, shear_surjective z, ?_⟩
  change missingFraction (X.image (shear z)) ≤ (missingFraction X) ^ 2
  rw [missingFraction_eq_compl, missingFraction_eq_compl, ← card_missing_slices, Fintype.card_prod, ZMod.card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hu : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hz hu.le
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg (((missingSlice X 0).card : ℝ) - (missingSlice X 1).card)]

end Shear

private abbrev Coords (r : ℕ) := Fin r → 𝔽₂

private theorem project_coords (k n : ℕ) (X : Finset (Coords (k + n))) :
    ∃ L : Coords (k + n) →ₗ[𝔽₂] Coords k, Function.Surjective L ∧
      missingFraction (X.image L) ≤ (missingFraction X) ^ (2 ^ n) := by
  induction n with
  | zero =>
    exact ⟨LinearMap.id, Function.surjective_id, by simp⟩
  | succ n ih =>
    let e : Coords (k + (n + 1)) ≃ₗ[𝔽₂] Coords (k + n) × 𝔽₂ :=
      LinearEquiv.ofFinrankEq _ _ (by simp [Coords, Module.finrank_prod, Nat.add_assoc])
    obtain ⟨z, hsurj, hz⟩ := exists_shear (X.image e)
    obtain ⟨L, hL, hbound⟩ := ih ((X.image e).image (shear z))
    refine ⟨L.comp ((shear z).comp e.toLinearMap), hL.comp (hsurj.comp e.surjective), ?_⟩
    have himage : X.image (L.comp ((shear z).comp e.toLinearMap)) =
        (((X.image e).image (shear z)).image L) := by rw [image_image, image_image]; rfl
    rw [himage]
    calc
      _ ≤ _ := hbound
      _ ≤ ((missingFraction (X.image e)) ^ 2) ^ (2 ^ n) :=
        pow_le_pow_left₀ (missingFraction_nonneg _) hz _
      _ = _ := by rw [missingFraction_image_equiv e, ← pow_mul, pow_succ']

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [Fintype V]
  [AddCommGroup W] [Module 𝔽₂ W] [Fintype W] [DecidableEq W]

/-- In a smaller or equal target dimension, some surjective projection has missing fraction
at most the original missing fraction raised to the kernel size. -/
theorem exists_surjective_projection (X : Finset V)
    (hd : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) V) :
    ∃ L : V →ₗ[ZMod 2] W, Function.Surjective L ∧
      1 - ((X.image L).card : ℝ) / Fintype.card W ≤
        (1 - (X.card : ℝ) / Fintype.card V) ^
          (2 ^ (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) W) : ℕ) := by
  let k := Module.finrank 𝔽₂ W
  let n := Module.finrank 𝔽₂ V - k
  let e : V ≃ₗ[𝔽₂] Coords (k + n) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun]
    dsimp [n, k]
    omega)
  let f : Coords k ≃ₗ[𝔽₂] W := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
  obtain ⟨L, hsurj, hbound⟩ := project_coords k n (X.image e)
  refine ⟨f.toLinearMap.comp (L.comp e.toLinearMap),
    f.surjective.comp (hsurj.comp e.surjective), ?_⟩
  change missingFraction (X.image _) ≤ (missingFraction X) ^ (2 ^ n)
  have himage : X.image (f.toLinearMap.comp (L.comp e.toLinearMap)) =
      (((X.image e).image L).image f) := by rw [image_image, image_image]; rfl
  rw [himage, missingFraction_image_equiv f]
  simpa only [missingFraction_image_equiv e] using hbound

/-- For any target dimension some binary linear map occupies at least
`m * (1 - exp (-|X| / m))` cells, where `m` is the target size. -/
theorem exists_projection (X : Finset V) :
    ∃ L : V →ₗ[ZMod 2] W, (Fintype.card W : ℝ) *
      (1 - Real.exp (-(X.card : ℝ) / Fintype.card W)) ≤ (X.image L).card := by
  have hm : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  by_cases hd : Module.finrank 𝔽₂ W ≤ Module.finrank 𝔽₂ V
  · obtain ⟨L, _, hbound⟩ := exists_surjective_projection X hd
    let d := 2 ^ (Module.finrank 𝔽₂ V - Module.finrank 𝔽₂ W)
    have hcard : Fintype.card V = d * Fintype.card W := by
      dsimp [d]
      rw [Module.card_eq_pow_finrank (K := 𝔽₂) (V := V),
        Module.card_eq_pow_finrank (K := 𝔽₂) (V := W), ZMod.card, ← pow_add,
        Nat.sub_add_cancel hd]
    have hbase : 1 - (X.card : ℝ) / Fintype.card V ≤
        Real.exp (-(X.card : ℝ) / Fintype.card V) := by
      rw [neg_div]
      linarith only [Real.add_one_le_exp (-((X.card : ℝ) / Fintype.card V))]
    have hpow := pow_le_pow_left₀ (missingFraction_nonneg X) hbase d
    have hdpos : (0 : ℝ) < d := by dsimp [d]; positivity
    have hexp : (Real.exp (-(X.card : ℝ) / Fintype.card V)) ^ d =
        Real.exp (-(X.card : ℝ) / Fintype.card W) := by
      rw [← Real.exp_nat_mul, hcard, Nat.cast_mul]
      congr 1
      field_simp
    refine ⟨L, ?_⟩
    apply (le_div_iff₀' hm).mp
    linarith only [hbound.trans (hpow.trans_eq hexp)]
  · obtain ⟨L, hinj⟩ := finrank_le_iff_exists_linearMap.mp (le_of_not_ge hd)
    refine ⟨L, ?_⟩
    rw [card_image_of_injective _ hinj]
    apply (le_div_iff₀' hm).mp
    rw [neg_div]
    linarith only [Real.add_one_le_exp (-((X.card : ℝ) / Fintype.card W))]

end ErdosSwarm.Erdos530BinaryProjection
