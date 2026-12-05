import ErdosSwarm.Erdos530ProjectionMoments
import Mathlib.GroupTheory.Coset.Card

/-!
# Collision moments by affine rank for Erdős problem 530

Let the target of a uniformly chosen linear map have cardinality `q`. A nonempty
set of affine rank `d` has a single image point with probability `1 / q^d`.
Grouping the unordered subsets by rank gives the exact correction to the
full-rank term at every positive order. These are the finite identities in
§2 of `experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`.
For pairs in a plane of order `p`, this specializes to the collision probability
`1 / p²` used in the [October 2026 report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794).
-/

namespace ErdosSwarm.Erdos530RankMoments

open Finset Module Erdos530ProjectionMoments Erdos530ConditionalProjection
open scoped Classical

variable (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Dimension of the span of all differences of points of `T`. -/
noncomputable def affineRank (T : Finset V) : ℕ :=
  finrank F (vectorSpan F (T : Set V))

/-- Number of unordered `j`-element subsets of `A` of affine rank `d`. -/
noncomputable def rankCount (A : Finset V) (j d : ℕ) : ℕ :=
  ((A.powersetCard j).filter fun T => affineRank F T = d).card

theorem affineRank_lt_card {T : Finset V} (hT : T.Nonempty) : affineRank F T < T.card := by
  let : Nonempty T := hT.to_subtype
  have hr : Set.range (fun t : T => (t : V)) = (T : Set V) := Subtype.range_coe
  have h := finrank_vectorSpan_range_add_one_le F (fun t : T => (t : V))
  rw [hr, Fintype.card_coe] at h
  exact h

/-- Rank zero occurs precisely on the empty set and the singletons. -/
theorem affineRank_eq_zero_iff (T : Finset V) : affineRank F T = 0 ↔ T.card ≤ 1 := by
  let : FiniteDimensional F (vectorSpan F (T : Set V)) :=
    finiteDimensional_vectorSpan_of_finite F T.finite_toSet
  rw [affineRank, Submodule.finrank_eq_zero, vectorSpan_eq_bot_iff_subsingleton,
    card_le_one_iff_subsingleton]

/-- A subset of at least two elements cannot contribute to the rank-zero stratum. -/
theorem rankCount_zero_of_one_lt (A : Finset V) {j : ℕ} (hj : 1 < j) :
    rankCount F A j 0 = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro T hT hzero
  exact hj.not_ge ((mem_powersetCard.mp hT).2 ▸ (affineRank_eq_zero_iff F T).mp hzero)

/-- Sum by affine rank, with one contribution for each unordered subset. -/
theorem sum_rankCount_mul (A : Finset V) {j : ℕ} (hj : 0 < j) (f : ℕ → ℝ) :
    ∑ d ∈ range j, (rankCount F A j d : ℝ) * f d =
      ∑ T ∈ A.powersetCard j, f (affineRank F T) := by
  have hr (T : Finset V) (hT : T ∈ A.powersetCard j) : affineRank F T ∈ range j := by
    rw [mem_range, ← (mem_powersetCard.mp hT).2]
    apply affineRank_lt_card
    exact card_pos.mp ((mem_powersetCard.mp hT).2.symm ▸ hj)
  simpa only [rankCount, sum_const, nsmul_eq_mul] using sum_fiberwise_of_maps_to' hr f

variable (W : Type*) [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
  [Fintype (V →ₗ[F] W)]

/-- A collision is equivalent to vanishing on the direction space. Restriction
to this space is surjective and its kernel consists exactly of the colliding maps. -/
theorem pow_mul_card_colliding_maps {T : Finset V} (hT : T.Nonempty) :
    Fintype.card W ^ affineRank F T *
      (univ.filter fun L : V →ₗ[F] W => (T.image L).card = 1).card =
      Fintype.card (V →ₗ[F] W) := by
  let S := vectorSpan F (T : Set V)
  let : FiniteDimensional F S := finiteDimensional_vectorSpan_of_finite F T.finite_toSet
  let res : (V →ₗ[F] W) →ₗ[F] (S →ₗ[F] W) := LinearMap.domRestrict' S
  have hsurj : Function.Surjective res := fun f => f.exists_extend
  have hcod : Nat.card (S →ₗ[F] W) = Fintype.card W ^ affineRank F T := by
    rw [Nat.card_congr ((finBasis F S).constr (M' := W) F).symm.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    rfl
  have hker (L : V →ₗ[F] W) : L ∈ res.ker ↔ (T.image L).card = 1 := by
    rw [← vectorSpan_le_ker_iff_card_image_eq_one hT]
    exact ⟨fun h x hx => DFunLike.congr_fun (show res L = 0 from h) (⟨x, hx⟩ : S),
      fun h => LinearMap.ext fun x => h x.property⟩
  have hcount : Nat.card res.ker =
      (univ.filter fun L : V →ₗ[F] W => (T.image L).card = 1).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hker), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  calc
    _ = Nat.card ((V →ₗ[F] W) ⧸ res.ker) * Nat.card res.ker := by
      rw [Nat.card_congr (res.quotKerEquivOfSurjective hsurj).toEquiv, hcod, hcount]
    _ = Nat.card (V →ₗ[F] W) := res.ker.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup.symm
    _ = _ := Nat.card_eq_fintype_card

/-- Fraction of all linear maps that take a single value on a nonempty set. -/
theorem collisionWeight_eq_one_div_pow {T : Finset V} (hT : T.Nonempty) :
    collisionWeight F W T = 1 / (Fintype.card W : ℝ) ^ affineRank F T := by
  unfold collisionWeight
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).2
  rw [one_mul, mul_comm]
  exact_mod_cast pow_mul_card_colliding_maps F W hT

variable [DecidableEq V]

/-- Normalized collision moment as a sum over all rank strata. -/
theorem meanCollisions_div_card_eq_rank_sum (A : Finset V) {j : ℕ} (hj : 0 < j) :
    meanCollisions F W A j / Fintype.card W =
      ∑ d ∈ range j, (rankCount F A j d : ℝ) * (1 / (Fintype.card W : ℝ) ^ (d + 1)) := by
  rw [sum_rankCount_mul F A hj, meanCollisions_eq_sum, sum_div]
  apply sum_congr rfl
  intro T hT
  have hne : T.Nonempty := card_pos.mp ((mem_powersetCard.mp hT).2.symm ▸ hj)
  rw [collisionWeight_eq_one_div_pow F W hne, div_div, pow_succ]

/-- Every unordered subset receives the full-rank weight first. The sum
adds the exact excess for ranks below `j − 1`. -/
theorem meanCollisions_div_card_eq_correction (A : Finset V) {j : ℕ} (hj : 0 < j) :
    meanCollisions F W A j / Fintype.card W =
      (A.card.choose j : ℝ) / (Fintype.card W : ℝ) ^ j +
        ∑ d ∈ range (j - 1), (rankCount F A j d : ℝ) *
          (1 / (Fintype.card W : ℝ) ^ (d + 1) - 1 / (Fintype.card W : ℝ) ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let q : ℝ := Fintype.card W
  let B (d : ℕ) : ℝ := rankCount F A (k + 1) d
  have hbase : ∑ d ∈ range (k + 1), B d * (1 / q ^ (k + 1)) =
      (A.card.choose (k + 1) : ℝ) / q ^ (k + 1) := by
    calc
      _ = ∑ _T ∈ A.powersetCard (k + 1), 1 / q ^ (k + 1) :=
        sum_rankCount_mul F A k.succ_pos (fun _ => 1 / q ^ (k + 1))
      _ = _ := by simp [div_eq_mul_inv]
  rw [meanCollisions_div_card_eq_rank_sum F W A hj]
  change ∑ d ∈ range (k + 1), B d * (1 / q ^ (d + 1)) =
    _ + ∑ d ∈ range k, B d * (1 / q ^ (d + 1) - 1 / q ^ (k + 1))
  rw [← hbase]
  have hlast : ∑ d ∈ range (k + 1), B d * (1 / q ^ (d + 1) - 1 / q ^ (k + 1)) =
      ∑ d ∈ range k, B d * (1 / q ^ (d + 1) - 1 / q ^ (k + 1)) := by
    rw [sum_range_succ]
    simp
  rw [← hlast, ← sum_add_distrib]
  exact sum_congr rfl fun d _ => by ring

end ErdosSwarm.Erdos530RankMoments
