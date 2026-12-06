import ErdosSwarm.Erdos955FiniteTargets

/-!
# Aliquot collisions after deleting a small set of inputs

Erdős problem 955 is equivalent to the existence, at each sufficiently large cutoff,
of a set of at most `η X` inputs whose deletion leaves at most `C X` ordered
collisions. The sum runs over the full image of the retained positive inputs.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)

/-- The number of ordered pairs of inputs in `U` with equal aliquot sum,
including the diagonal pairs. -/
def aliquotCollisionCount (U : Finset ℕ) : ℕ :=
  ∑ a ∈ U.image s, (U.filter fun n => s n = a).card ^ 2

/-- For each deletion tolerance, one constant works at all sufficiently large
cutoffs. At each cutoff all collisions are counted on the same retained set. -/
def RetainedCollisionBound : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∃ E ⊆ Ioc 0 X, (E.card : ℝ) ≤ η * X ∧
      (aliquotCollisionCount (Ioc 0 X \ E) : ℝ) ≤ C * X

private theorem aliquotCollisionCount_le_of_fiber_le (U : Finset ℕ) {K : ℕ}
    (hK : ∀ a ∈ U.image s, (U.filter fun n => s n = a).card ≤ K) :
    aliquotCollisionCount U ≤ K * U.card := calc
  _ ≤ ∑ a ∈ U.image s, K * (U.filter fun n => s n = a).card := by
    apply sum_le_sum
    intro a ha
    rw [sq]
    exact Nat.mul_le_mul_right _ (hK a ha)
  _ = K * U.card := by rw [← mul_sum, ← card_eq_sum_card_image s U]

private theorem retainedCollisionBound_of_heavyFiberBound (h : HeavyFiberBound) :
    RetainedCollisionBound := by
  intro η hη
  obtain ⟨K, hK⟩ := h η hη
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hK] with X hheavy
  let E := (Ioc 0 X).filter fun n => K < aliquotFiberCard X (s n)
  let U := Ioc 0 X \ E
  have hU : U ⊆ Ioc 0 X := sdiff_subset
  refine ⟨E, filter_subset .., hheavy, ?_⟩
  have hlight (a : ℕ) (ha : a ∈ U.image s) : (U.filter fun n => s n = a).card ≤ K := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    have hfull : aliquotFiberCard X (s n) ≤ K := le_of_not_gt fun hlarge =>
      (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨hU hn, hlarge⟩)
    exact (card_le_card (filter_subset_filter _ hU)).trans hfull
  have hsize : U.card ≤ X := by simpa using card_le_card hU
  exact_mod_cast (aliquotCollisionCount_le_of_fiber_le U hlight).trans
    (Nat.mul_le_mul (Nat.le_succ K) hsize)

/-- The number of retained hits on any finite target, squared, is bounded by
the target size times the collision count on all retained inputs. -/
theorem card_preimage_sq_le_card_mul_aliquotCollisionCount (U B : Finset ℕ) :
    (U.filter fun n => s n ∈ B).card ^ 2 ≤ B.card * aliquotCollisionCount U := by
  let T := B ∩ U.image s
  have hhits : U.filter (fun n => s n ∈ B) = U.filter (fun n => s n ∈ T) :=
    filter_congr fun n hn => by simp [T, mem_image_of_mem s hn]
  calc
    _ = (∑ a ∈ T, (U.filter fun n => s n = a).card) ^ 2 := by
      rw [sum_card_fiberwise_eq_card_filter, hhits]
    _ ≤ T.card * ∑ a ∈ T, (U.filter fun n => s n = a).card ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ B.card * aliquotCollisionCount U := Nat.mul_le_mul
      (card_le_card inter_subset_left) (sum_le_sum_of_subset inter_subset_right)

private theorem finiteTargetBound_of_retainedCollisionBound (h : RetainedCollisionBound) :
    FiniteTargetBound := by
  intro η hη
  obtain ⟨C, hC, hdel⟩ := h (η / 2) (half_pos hη)
  refine ⟨(η / 2) ^ 2 / C, by positivity, ?_⟩
  filter_upwards [hdel] with X hX
  obtain ⟨E, hEI, hsize, hmoment⟩ := hX
  let U := Ioc 0 X \ E
  intro B hB
  have hret : ((U.filter fun n => s n ∈ B).card : ℝ) ≤ η / 2 * X := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
    calc
      _ ≤ (B.card : ℝ) * aliquotCollisionCount U := by
        exact_mod_cast card_preimage_sq_le_card_mul_aliquotCollisionCount U B
      _ ≤ ((η / 2) ^ 2 / C * X) * (C * X) :=
        mul_le_mul hB hmoment (Nat.cast_nonneg _) (by positivity)
      _ = (η / 2 * X) ^ 2 := by rw [mul_mul_mul_comm, div_mul_cancel₀ _ hC.ne', mul_pow, sq (X : ℝ)]
  have hsplit : ((Ioc 0 X).filter fun n => s n ∈ B).card ≤
      E.card + (U.filter fun n => s n ∈ B).card := calc
    _ = ((E.filter fun n => s n ∈ B) ∪ (U.filter fun n => s n ∈ B)).card := by
      rw [← filter_union, show E ∪ U = Ioc 0 X from union_sdiff_of_subset hEI]
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_right (card_filter_le ..) _)
  calc
    _ ≤ (E.card : ℝ) + (U.filter fun n => s n ∈ B).card := by exact_mod_cast hsplit
    _ ≤ η / 2 * X + η / 2 * X := add_le_add hsize hret
    _ = _ := by ring

/-- The Erdős–Granville–Pomerance–Spiro conjecture is equivalent to a linear
collision bound after deleting an arbitrarily small proportion of the inputs. -/
theorem erdos_955_iff_retainedCollisionBound :
    (type_of% @_root_.Erdos955.erdos_955) ↔ RetainedCollisionBound :=
  ⟨fun h => retainedCollisionBound_of_heavyFiberBound (erdos_955_iff_heavyFiberBound.mp h),
    fun h => erdos_955_iff_finiteTargetBound.mpr (finiteTargetBound_of_retainedCollisionBound h)⟩

end ErdosSwarm.Erdos955
