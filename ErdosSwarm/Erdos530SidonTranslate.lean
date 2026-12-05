import ErdosSwarm.Erdos530ZModCount
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translation variance for Sidon templates in Erdős problem 530

For a uniform translate of a strict Sidon template in a finite abelian group,
the variance of the intersection size depends on the template only through its
cardinality and its missing nonzero differences. The formula applies to each
fixed image and template, so both may be chosen before drawing the translation.
-/

namespace ErdosSwarm.Erdos530SidonTranslate

open Finset
open scoped BigOperators Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Size of the intersection of `I` with one translate of `T`. -/
def translateHits (I T : Finset G) (z : G) : ℕ := (I ∩ (z +ᵥ T)).card

/-- Count hits from the template side. -/
theorem translateHits_eq_card_filter (I T : Finset G) (z : G) :
    translateHits I T z = (T.filter fun a => z + a ∈ I).card := by
  have h : I ∩ (z +ᵥ T) = (T.filter fun a => z + a ∈ I).image (z + ·) := by
    ext x
    simp only [mem_inter, mem_vadd_finset, vadd_eq_add, mem_image, mem_filter]
    constructor
    · rintro ⟨hx, a, ha, rfl⟩
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hx⟩, rfl⟩
      exact ⟨hx, a, ha, rfl⟩
  rw [translateHits, h, card_image_of_injective _ (fun _ _ e => add_left_cancel e)]

/-- Count hits from the image side. With `I = T` this is the difference multiplicity. -/
theorem translateHits_eq_card_filter_sub (I T : Finset G) (z : G) :
    translateHits I T z = (I.filter fun x => x - z ∈ T).card := by
  apply congrArg Finset.card
  ext x
  simp only [mem_inter, mem_vadd_finset, vadd_eq_add, mem_filter, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [add_sub_cancel_left] using ha
  · intro hx
    exact ⟨x - z, hx, by abel⟩

variable [Fintype G]

/-- The shifts for which `A` meets the translate of `B` form the difference set `A - B`. -/
theorem filter_pos_translateHits_eq_sub (A B : Finset G) :
    (univ.filter fun z : G => 0 < translateHits A B z) = A - B := by
  ext z
  simp only [mem_filter, mem_univ, true_and, translateHits_eq_card_filter, card_pos,
    filter_nonempty_iff, mem_sub, sub_eq_iff_eq_add]
  constructor
  · rintro ⟨b, hb, hzb⟩
    exact ⟨z + b, hzb, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, ha⟩

/-- At most `A.card * B.card` shifts give an overlap. -/
theorem card_pos_translateHits_le (A B : Finset G) :
    (univ.filter fun z : G => 0 < translateHits A B z).card ≤ A.card * B.card := by
  rw [filter_pos_translateHits_eq_sub]
  exact card_sub_le

/-- Nonzero group elements with no representation as a difference in the template. -/
def missingDifferences (T : Finset G) : Finset G :=
  (univ.erase 0) \ (T.offDiag.image fun u => u.1 - u.2)

/-- Membership expressed using the ordinary difference set. -/
theorem mem_missingDifferences {T : Finset G} {d : G} :
    d ∈ missingDifferences T ↔ d ≠ 0 ∧ d ∉ T - T := by
  simp only [missingDifferences, mem_sdiff, mem_erase, mem_univ, and_true, mem_image, mem_sub]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    rintro ⟨a, ha, b, hb, rfl⟩
    exact h ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, sub_ne_zero.mp hd⟩, rfl⟩
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    rintro ⟨⟨a, b⟩, hp, rfl⟩
    exact h ⟨a, (mem_offDiag.mp hp).1, b, (mem_offDiag.mp hp).2.1, rfl⟩

private def pointIndicator (I : Finset G) (x : G) : ℝ := if x ∈ I then 1 else 0

omit [Fintype G] in
private theorem hits_eq_sum (I T : Finset G) (z : G) :
    (translateHits I T z : ℝ) = ∑ a ∈ T, pointIndicator I (z + a) := by
  simp [translateHits_eq_card_filter, pointIndicator, sum_boole]

private theorem sum_translateHits (I T : Finset G) :
    (∑ z : G, (translateHits I T z : ℝ)) = T.card * I.card := by
  have shift (a : G) : (∑ z : G, pointIndicator I (z + a)) = I.card := by
    calc
      _ = ∑ x : G, pointIndicator I x :=
        Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
      _ = _ := by simp [pointIndicator]
  simp_rw [hits_eq_sum]
  rw [sum_comm]
  simp [shift]

/-- The mean over all translations is the template size times the density of `I`. -/
theorem expect_translateHits (I T : Finset G) :
    (𝔼 z : G, (translateHits I T z : ℝ)) = T.card * ((I.card : ℝ) / Fintype.card G) := by
  rw [Fintype.expect_eq_sum_div_card, sum_translateHits, mul_div_assoc]

private theorem sum_shift_product (I : Finset G) (a b : G) :
    (∑ z : G, pointIndicator I (z + a) * pointIndicator I (z + b)) =
      translateHits I I (a - b) := by
  calc
    _ = ∑ u : G, pointIndicator I (a - b + u) * pointIndicator I u := by
      apply Fintype.sum_equiv (Equiv.addRight b)
      intro z
      change _ = pointIndicator I (a - b + (z + b)) * pointIndicator I (z + b)
      rw [show a - b + (z + b) = z + a by abel]
    _ = _ := by
      rw [hits_eq_sum]
      simp only [pointIndicator, mul_ite, mul_one, mul_zero, ← sum_filter]
      simp

/-- Sum over ordered pairs by their difference. Sidonicity supplies exactly one
pair for each represented nonzero difference, while zero has `T.card` pairs. -/
private theorem sum_pair_difference (T : Finset G) (hT : IsSidon (T : Set G)) (f : G → ℝ) :
    (∑ a ∈ T, ∑ b ∈ T, f (a - b)) =
      ((T.card : ℝ) - 1) * f 0 + ∑ d : G, f d - ∑ d ∈ missingDifferences T, f d := by
  let diff (u : G × G) := u.1 - u.2
  let U := T.offDiag.image diff
  have hinj : (T.offDiag : Set (G × G)).InjOn diff := by
    simpa only [coe_offDiag] using sidon_injOn_sub_offDiag hT
  have hsub : U ⊆ univ.erase 0 := by
    rintro _ hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hu).2.2, mem_univ _⟩
  have hsplit : (∑ d ∈ missingDifferences T, f d) + (∑ u ∈ T.offDiag, f (diff u)) =
      ∑ d ∈ univ.erase 0, f d := by
    rw [← sum_image hinj]
    exact sum_sdiff hsub
  have hall := sum_erase_add (univ : Finset G) f (mem_univ (0 : G))
  calc
    _ = ∑ u ∈ T ×ˢ T, f (diff u) := (sum_product' _ _ _).symm
    _ = T.card * f 0 + ∑ u ∈ T.offDiag, f (diff u) := by
      rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
      simp [diff]
    _ = _ := by linarith

/-- Counting represented and missing differences for a strict Sidon set. -/
theorem card_missingDifferences (T : Finset G) (hT : IsSidon (T : Set G)) :
    ((missingDifferences T).card : ℝ) =
      Fintype.card G - 1 - (T.card : ℝ) * (T.card - 1) := by
  have h := sum_pair_difference T hT (fun _ => 1)
  simp at h
  nlinarith

private theorem sum_sq_translateHits (I T : Finset G) (hT : IsSidon (T : Set G)) :
    (∑ z : G, (translateHits I T z : ℝ) ^ 2) =
      ((T.card : ℝ) - 1) * I.card + (I.card : ℝ) ^ 2 -
        ∑ d ∈ missingDifferences T, (translateHits I I d : ℝ) := by
  calc
    _ = ∑ a ∈ T, ∑ b ∈ T, ∑ z : G, pointIndicator I (z + a) * pointIndicator I (z + b) := by
      simp_rw [hits_eq_sum, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ T, ∑ b ∈ T, (translateHits I I (a - b) : ℝ) := by simp_rw [sum_shift_product]
    _ = _ := by
      rw [sum_pair_difference T hT (fun d => (translateHits I I d : ℝ)), sum_translateHits]
      simp [translateHits_eq_card_filter, sq]

/-- Variance of a uniformly translated template's occupied cardinality. -/
noncomputable def translateVariance (I T : Finset G) : ℝ :=
  𝔼 z : G, ((translateHits I T z : ℝ) - T.card * ((I.card : ℝ) / Fintype.card G)) ^ 2

/-- Exact translation variance. For `d` missing from the template,
`translateHits I I d` counts the elements `x ∈ I` with `x - d ∈ I`. -/
theorem translateVariance_eq (I T : Finset G) (hT : IsSidon (T : Set G)) :
    let α := (I.card : ℝ) / Fintype.card G
    translateVariance I T = (T.card - 1 : ℝ) * α * (1 - α) +
      (missingDifferences T).card * α ^ 2 -
        (∑ d ∈ missingDifferences T, (translateHits I I d : ℝ)) / Fintype.card G := by
  let μ := (T.card : ℝ) * ((I.card : ℝ) / Fintype.card G)
  have poly (x : ℝ) : (x - μ) ^ 2 = x ^ 2 - (2 * μ) * x + μ ^ 2 := by ring
  change (𝔼 z : G, ((translateHits I T z : ℝ) - μ) ^ 2) = _
  simp_rw [poly]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_translateHits, Fintype.expect_eq_sum_div_card, sum_sq_translateHits I T hT,
    card_missingDifferences T hT]
  dsimp [μ]
  field_simp
  ring

private theorem density_compl (I : Finset G) :
    ((Iᶜ.card : ℝ) / Fintype.card G) = 1 - (I.card : ℝ) / Fintype.card G := by
  rw [card_compl, Nat.cast_sub (card_le_univ I)]
  field_simp

/-- Passing to the complementary image preserves the variance of the hit count. -/
theorem translateVariance_compl (I T : Finset G) : translateVariance Iᶜ T = translateVariance I T := by
  have hits (z : G) : (translateHits Iᶜ T z : ℝ) + translateHits I T z = T.card := by
    have h := T.card_filter_add_card_filter_not (fun a => z + a ∈ I)
    simp only [translateHits_eq_card_filter, mem_compl]
    exact_mod_cast (add_comm _ _).trans h
  unfold translateVariance
  rw [density_compl]
  apply expect_congr rfl
  intro z _
  have negated :
      (translateHits Iᶜ T z : ℝ) - T.card * (1 - (I.card : ℝ) / Fintype.card G) =
        -((translateHits I T z : ℝ) - T.card * ((I.card : ℝ) / Fintype.card G)) := by
    linarith only [hits z]
  rw [negated, neg_sq]

/-- Bounding the two missing-difference sums below by zero, for the image and
its complement, gives a bound symmetric in the two densities. -/
theorem translateVariance_le (I T : Finset G) (hT : IsSidon (T : Set G)) :
    let α := (I.card : ℝ) / Fintype.card G
    translateVariance I T ≤ (T.card - 1 : ℝ) * α * (1 - α) +
      (missingDifferences T).card * min (α ^ 2) ((1 - α) ^ 2) := by
  let α := (I.card : ℝ) / Fintype.card G
  have bound (J : Finset G) :
      let β := (J.card : ℝ) / Fintype.card G
      translateVariance J T ≤ (T.card - 1 : ℝ) * β * (1 - β) +
        (missingDifferences T).card * β ^ 2 := by
    rw [translateVariance_eq J T hT]
    exact sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
  change translateVariance I T ≤ (T.card - 1 : ℝ) * α * (1 - α) +
    (missingDifferences T).card * min (α ^ 2) ((1 - α) ^ 2)
  rcases le_total (α ^ 2) ((1 - α) ^ 2) with h | h
  · rw [min_eq_left h]
    exact bound I
  · rw [min_eq_right h]
    have hc := bound Iᶜ
    dsimp only at hc
    rw [translateVariance_compl, density_compl, sub_sub_cancel] at hc
    linarith only [hc]

/-- If every nonzero difference occurs, the density determines the variance exactly. -/
theorem translateVariance_eq_of_missing_empty (I T : Finset G) (hT : IsSidon (T : Set G))
    (hD : missingDifferences T = ∅) :
    let α := (I.card : ℝ) / Fintype.card G
    translateVariance I T = (T.card - 1 : ℝ) * α * (1 - α) := by
  simp [translateVariance_eq I T hT, hD]

/-- For a size-`t` Sidon template in a group of order `t²`, the variance
is at most `(t−1)/2`, uniformly in the image. -/
theorem translateVariance_le_half_of_card_sq (I T : Finset G) (hT : IsSidon (T : Set G))
    (hsize : Fintype.card G = T.card ^ 2) :
    translateVariance I T ≤ ((T.card : ℝ) - 1) / 2 := by
  let α := (I.card : ℝ) / Fintype.card G
  have hpos : 0 < T.card := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hsize
  have ht : 0 ≤ (T.card : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hpos)
  have hD : ((missingDifferences T).card : ℝ) = (T.card : ℝ) - 1 := by
    rw [card_missingDifferences T hT, hsize, Nat.cast_pow]
    ring
  have h := translateVariance_le I T hT
  change translateVariance I T ≤ (T.card - 1 : ℝ) * α * (1 - α) +
    (missingDifferences T).card * min (α ^ 2) ((1 - α) ^ 2) at h
  rw [hD] at h
  have bound (x : ℝ) (hx : min (α ^ 2) ((1 - α) ^ 2) ≤ x) :=
    h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx ht))
  rcases le_total α (1 / 2) with hα | hα
  · nlinarith only [bound _ (min_le_left ..), mul_le_mul_of_nonneg_left hα ht]
  · nlinarith only [bound _ (min_le_right ..), mul_le_mul_of_nonneg_left hα ht]

end ErdosSwarm.Erdos530SidonTranslate
