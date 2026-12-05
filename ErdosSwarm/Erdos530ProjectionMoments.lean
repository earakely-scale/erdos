import ErdosSwarm.Erdos530ConditionalProjection
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Mean collision counts for Erdős problem 530

Equations (3) and (4) of §1 of
`experiments/erdos530/lower-middle-energy2/box-occupancy/NOTES.md` count
unordered subsets under a uniform linear map, including the zero map. The
target cardinality `q` is `p²` for a plane over a field of order `p`. The pair term
recovers the projection count in [Proposition 7.2 of the October 2026
report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794).
-/

namespace ErdosSwarm.Erdos530ProjectionMoments

open Finset Erdos530Monochromatic Erdos530ConditionalProjection
open scoped Classical

variable (F : Type*) {V : Type*} (W : Type*) [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Fintype (V →ₗ[F] W)] [DecidableEq W]

/-- Fraction of linear maps that take a single value on `T`. -/
noncomputable def collisionWeight (T : Finset V) : ℝ :=
  ((univ.filter fun L : V →ₗ[F] W => (T.image L).card = 1).card : ℝ) /
    Fintype.card (V →ₗ[F] W)

/-- Mean number of monochromatic `k`-subsets of `A` over all linear maps. -/
noncomputable def meanCollisions [DecidableEq V] (A : Finset V) (k : ℕ) : ℝ :=
  (∑ L : V →ₗ[F] W, ((monoSubsets A L k).card : ℝ)) / Fintype.card (V →ₗ[F] W)

/-- Number of points of `A` in the affine span of `T`. -/
noncomputable def spanCount (A T : Finset V) : ℕ :=
  (A.filter fun x => x ∈ affineSpan F (T : Set V)).card

theorem collisionWeight_nonneg (T : Finset V) : 0 ≤ collisionWeight F W T :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable [DecidableEq V]

/-- On the `k`-subsets of `A`, the weight counts the maps appearing in the
accepted definition of `monoSubsets`. -/
theorem collisionWeight_eq_monoSubsets {A T : Finset V} {k : ℕ} (hT : T ∈ A.powersetCard k) :
    collisionWeight F W T =
      ((univ.filter fun L : V →ₗ[F] W => T ∈ monoSubsets A L k).card : ℝ) /
        Fintype.card (V →ₗ[F] W) := by
  obtain ⟨hTA, hcard⟩ := mem_powersetCard.mp hT
  simp only [collisionWeight, mem_monoSubsets, hTA, hcard, eq_self, true_and]

/-- Double count incidences of linear maps with their monochromatic subsets. -/
theorem meanCollisions_eq_sum (A : Finset V) (k : ℕ) :
    meanCollisions F W A k = ∑ T ∈ A.powersetCard k, collisionWeight F W T := by
  unfold meanCollisions collisionWeight monoSubsets
  simp only [← sum_div, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]

theorem collisionWeight_insert_of_mem {T : Finset V} (hT : T.Nonempty) {x : V}
    (hx : x ∈ affineSpan F (T : Set V)) :
    collisionWeight F W (insert x T) = collisionWeight F W T := by
  simp only [collisionWeight, filter_insert_collision_of_mem hT hx]

variable [Fintype W]

theorem collisionWeight_insert_of_notMem {T : Finset V} (hT : T.Nonempty) {x : V}
    (hx : x ∉ affineSpan F (T : Set V)) :
    collisionWeight F W (insert x T) = collisionWeight F W T / Fintype.card W := by
  have h := card_insert_collision_of_notMem (W := W) hT hx
  have h' : (Fintype.card W : ℝ) *
      ((univ.filter fun L : V →ₗ[F] W => ((insert x T).image L).card = 1).card : ℝ) =
      (univ.filter fun L : V →ₗ[F] W => (T.image L).card = 1).card := by exact_mod_cast h
  unfold collisionWeight
  rw [← h']
  field_simp

/-- Every two-point subset collides with probability `1 / q`. -/
theorem collisionWeight_pair {T : Finset V} (hT : T.card = 2) :
    collisionWeight F W T = 1 / Fintype.card W := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hT
  have hx : a ∉ affineSpan F (({b} : Finset V) : Set V) := by
    simpa only [coe_singleton, AffineSubspace.mem_affineSpan_singleton] using hab
  rw [collisionWeight_insert_of_notMem F W (singleton_nonempty b) hx]
  simp [collisionWeight, Fintype.card_ne_zero]

/-- The expected number of colliding pairs is the pair term in equation (3). -/
theorem meanCollisions_two (A : Finset V) :
    meanCollisions F W A 2 = (A.card.choose 2 : ℝ) / Fintype.card W := by
  rw [meanCollisions_eq_sum]
  calc
    _ = ∑ _T ∈ A.powersetCard 2, (1 : ℝ) / Fintype.card W :=
      sum_congr rfl fun _ h => collisionWeight_pair F W (mem_powersetCard.mp h).2
    _ = _ := by simp [div_eq_mul_inv]

/-- The weight of an unordered triple is determined by collinearity, independently
of the choice or ordering of its three points. -/
theorem collisionWeight_three {T : Finset V} (hT : T.card = 3) :
    collisionWeight F W T =
      if Collinear F (T : Set V) then (1 : ℝ) / Fintype.card W else 1 / (Fintype.card W : ℝ) ^ 2 := by
  obtain ⟨a, b, c, -, -, hbc, rfl⟩ := card_eq_three.mp hT
  have hpair : ({b, c} : Finset V).card = 2 := by simp [hbc]
  have hline : Collinear F (({a, b, c} : Finset V) : Set V) ↔
      a ∈ affineSpan F (({b, c} : Finset V) : Set V) := by
    simp only [coe_insert, coe_singleton]
    exact ⟨fun h => h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hbc,
      collinear_insert_of_mem_affineSpan_pair⟩
  split_ifs with h
  · rw [collisionWeight_insert_of_mem F W (insert_nonempty b {c}) (hline.mp h),
      collisionWeight_pair F W hpair]
  · rw [collisionWeight_insert_of_notMem F W (insert_nonempty b {c}) (mt hline.mpr h),
      collisionWeight_pair F W hpair, div_div, sq]

/-- For a triple the weight is at least `1 / q²`, including the collinear case. -/
theorem collisionWeight_three_ge {T : Finset V} (hT : T.card = 3) :
    1 / (Fintype.card W : ℝ) ^ 2 ≤ collisionWeight F W T := by
  rw [collisionWeight_three F W hT]
  split_ifs
  · have hq : 1 ≤ (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos (α := W)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · exact le_rfl

/-- Equation (3), with the triple lower bound valid even when there are no triples. -/
theorem meanCollisions_three_ge (A : Finset V) :
    (A.card.choose 3 : ℝ) / (Fintype.card W : ℝ) ^ 2 ≤ meanCollisions F W A 3 := by
  rw [meanCollisions_eq_sum]
  calc
    _ = ∑ _T ∈ A.powersetCard 3, (1 : ℝ) / (Fintype.card W : ℝ) ^ 2 := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun _ h => collisionWeight_three_ge F W (mem_powersetCard.mp h).2

theorem meanCollisions_three_pos {A : Finset V} (hA : 3 ≤ A.card) :
    0 < meanCollisions F W A 3 :=
  lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr (Nat.choose_pos hA))
    (sq_pos_of_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := W)))))
    (meanCollisions_three_ge F W A)

private theorem insert_collision_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {T : Finset α} (hT : T.Nonempty) (x : α) :
    ((insert x T).image f).card = 1 ↔ (T.image f).card = 1 ∧ f x ∈ T.image f := by
  rw [image_insert]
  by_cases h : f x ∈ T.image f
  · simp [h]
  · have hpos := (hT.image f).card_pos
    rw [card_insert_of_notMem h]
    simp only [h, and_false, iff_false]
    omega

/-- Rewrite the accepted marked-subset count as a sum over all possible insertions. -/
private theorem marked_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (f : α → β) {k : ℕ} (hk : 0 < k) :
    (k + 1) * (monoSubsets A f (k + 1)).card =
      ∑ T ∈ A.powersetCard k, ∑ x ∈ A \ T, if ((insert x T).image f).card = 1 then 1 else 0 := by
  rw [succ_mul_card_monoSubsets_succ A f hk, monoSubsets, sum_filter]
  refine sum_congr rfl fun T hTA => ?_
  have hT : T.Nonempty := card_pos.mp ((mem_powersetCard.mp hTA).2.symm ▸ hk)
  simp_rw [insert_collision_iff f hT]
  by_cases h : (T.image f).card = 1
  · simp only [h, if_true, true_and, extensions, card_filter]
  · simp [h]

omit [Fintype W] in
/-- Count each monochromatic `(k+1)`-subset once for each of its marked points. -/
theorem succ_mul_meanCollisions (A : Finset V) {k : ℕ} (hk : 0 < k) :
    ((k + 1 : ℕ) : ℝ) * meanCollisions F W A (k + 1) =
      ∑ T ∈ A.powersetCard k, ∑ x ∈ A \ T, collisionWeight F W (insert x T) := by
  have h : (k + 1) * ∑ L : V →ₗ[F] W, (monoSubsets A L (k + 1)).card =
      ∑ T ∈ A.powersetCard k, ∑ x ∈ A \ T,
        (univ.filter fun L : V →ₗ[F] W => ((insert x T).image L).card = 1).card := by
    rw [mul_sum]
    simp_rw [marked_sum A _ hk]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [sum_comm]
    simp only [card_filter]
  unfold meanCollisions collisionWeight
  simp only [← sum_div, ← mul_div_assoc]
  congr 1
  exact_mod_cast h

/-- Conditional on a collision of `T`, each of the other points in its span joins
the fibre, and each point outside joins with probability `1 / q`. -/
theorem sum_collisionWeight_insert (A T : Finset V) (hT : T.Nonempty) (hTA : T ⊆ A) :
    ∑ x ∈ A \ T, collisionWeight F W (insert x T) =
      collisionWeight F W T * ((spanCount F A T : ℝ) - T.card +
        ((A.card : ℝ) - spanCount F A T) / Fintype.card W) := by
  let B := A.filter fun x => x ∈ affineSpan F (T : Set V)
  have hBA : B ⊆ A := filter_subset _ _
  have hTB : T ⊆ B := fun x hx => mem_filter.mpr ⟨hTA hx, mem_affineSpan F hx⟩
  have hdis : Disjoint (A \ B) (B \ T) := disjoint_sdiff_self_left.mono_right sdiff_subset
  rw [← sdiff_union_sdiff_cancel hBA hTB, sum_union hdis]
  have hin : ∀ x ∈ B \ T, collisionWeight F W (insert x T) = collisionWeight F W T := by
    intro x hx
    exact collisionWeight_insert_of_mem F W hT (mem_filter.mp (mem_sdiff.mp hx).1).2
  have hout : ∀ x ∈ A \ B, collisionWeight F W (insert x T) =
      collisionWeight F W T / Fintype.card W := by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hx
    exact collisionWeight_insert_of_notMem F W hT (fun h => hb (mem_filter.mpr ⟨ha, h⟩))
  rw [sum_congr rfl hin, sum_congr rfl hout]
  simp only [sum_const, nsmul_eq_mul, cast_card_sdiff hTB, cast_card_sdiff hBA]
  change ((A.card : ℝ) - B.card) * _ + ((B.card : ℝ) - T.card) * _ =
    _ * ((B.card : ℝ) - T.card + ((A.card : ℝ) - B.card) / _)
  ring

/-- The exact fourth-moment identity (4). The weights are marginal probabilities,
so the formula allows arbitrary dependence between different fourth points. -/
theorem four_mul_meanCollisions_four (A : Finset V) :
    4 * meanCollisions F W A 4 = ∑ T ∈ A.powersetCard 3,
      collisionWeight F W T * ((spanCount F A T : ℝ) - 3 +
        ((A.card : ℝ) - spanCount F A T) / Fintype.card W) := by
  rw [show (4 : ℝ) = ((3 + 1 : ℕ) : ℝ) by norm_num, succ_mul_meanCollisions F W A (by decide : 0 < 3)]
  refine sum_congr rfl fun T h => ?_
  obtain ⟨hTA, hcard⟩ := mem_powersetCard.mp h
  have hT : T.Nonempty := card_pos.mp (by omega)
  simpa only [hcard, Nat.cast_ofNat] using sum_collisionWeight_insert F W A T hT hTA

/-- A uniform cap on the triple spans gives the upper bound in (4). -/
theorem four_mul_meanCollisions_four_le (A : Finset V) (M : ℝ)
    (hM : ∀ T ∈ A.powersetCard 3, (spanCount F A T : ℝ) ≤ M) :
    4 * meanCollisions F W A 4 ≤ meanCollisions F W A 3 *
      (M - 3 + ((A.card : ℝ) - 3) / Fintype.card W) := by
  rw [four_mul_meanCollisions_four, meanCollisions_eq_sum, sum_mul]
  refine sum_le_sum fun T h => mul_le_mul_of_nonneg_left ?_ (collisionWeight_nonneg F W T)
  obtain ⟨hTA, hcard⟩ := mem_powersetCard.mp h
  have hmin : 3 ≤ spanCount F A T := by
    rw [← hcard]
    exact card_le_card fun x hx => mem_filter.mpr ⟨hTA hx, mem_affineSpan F hx⟩
  have hmin' : 3 ≤ (spanCount F A T : ℝ) := by exact_mod_cast hmin
  exact add_le_add (sub_le_sub_right (hM T h) _)
    (div_le_div_of_nonneg_right (sub_le_sub_left hmin' _) (Nat.cast_nonneg _))

end ErdosSwarm.Erdos530ProjectionMoments
