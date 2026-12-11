import FormalConjectures.ErdosProblems.«657»

/-!
# Straus's isosceles-free sets (Erdős #657)

Formal Conjectures states `erdos_657.variants.straus`: for every `k` some set of `2 ^ k` points
of `ℝ^k` has no isosceles triangle and determines at most `2 ^ k - 1` distinct distances.

For `S ⊆ Fin k` let `pt S` have coordinate `√(2 ^ i)` at `i ∈ S` and `0` elsewhere. Then
`dist (pt S) (pt T) ^ 2 = ∑ i ∈ S ∆ T, 2 ^ i`, and binary expansions are unique, so the distance
determines the nonempty set `S ∆ T`. That gives at most `2 ^ k - 1` distances. Two equal sides
`S ∆ T = T ∆ R` of a triangle would force `S = R`, so no triangle is isosceles.
-/

namespace ErdosSwarm.Erdos657

open Finset
open scoped EuclideanGeometry

/-- The binary weight `∑ i ∈ U, 2 ^ i` of a set of coordinates. -/
def weight {k : ℕ} (U : Finset (Fin k)) : ℕ := ∑ i ∈ U, 2 ^ (i : ℕ)

theorem weight_injective (k : ℕ) : Function.Injective (weight (k := k)) := by
  intro U V h
  apply Finset.map_injective Fin.valEmbedding
  have h' : ∑ i ∈ U.map Fin.valEmbedding, 2 ^ i = ∑ i ∈ V.map Fin.valEmbedding, 2 ^ i := by
    simpa [weight, Finset.sum_map] using h
  have h2 := congrArg (fun n => n.bitIndices.toFinset) h'
  simp only [Finset.toFinset_bitIndices_sum_two_pow] at h2
  exact h2

/-- Straus's point for the coordinate set `S`. -/
noncomputable def pt {k : ℕ} (S : Finset (Fin k)) : ℝ^k :=
  WithLp.toLp 2 fun i => if i ∈ S then Real.sqrt (2 ^ (i : ℕ)) else 0

theorem dist_pt_sq {k : ℕ} (S T : Finset (Fin k)) :
    dist (pt S) (pt T) ^ 2 = (weight (symmDiff S T) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  have h : ∀ i, dist (pt S i) (pt T i) ^ 2 =
      if i ∈ symmDiff S T then (2 : ℝ) ^ (i : ℕ) else 0 := by
    intro i
    have h2 : (0 : ℝ) ≤ 2 ^ (i : ℕ) := by positivity
    simp only [pt, PiLp.toLp_apply, Real.dist_eq, sq_abs, Finset.mem_symmDiff]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT, Real.sq_sqrt h2]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_mem, Finset.univ_inter]
  simp [weight]

theorem dist_pt {k : ℕ} (S T : Finset (Fin k)) :
    dist (pt S) (pt T) = Real.sqrt (weight (symmDiff S T)) := by
  rw [← dist_pt_sq, Real.sqrt_sq dist_nonneg]

theorem symmDiff_eq_of_dist_eq {k : ℕ} {S T U V : Finset (Fin k)}
    (h : dist (pt S) (pt T) = dist (pt U) (pt V)) : symmDiff S T = symmDiff U V := by
  have h2 := congrArg (· ^ 2) h
  simp only [dist_pt_sq] at h2
  exact weight_injective k (by exact_mod_cast h2)

theorem pt_injective (k : ℕ) : Function.Injective (pt (k := k)) := by
  intro S T h
  have : symmDiff S T = symmDiff S S :=
    symmDiff_eq_of_dist_eq (by rw [h, dist_self])
  rw [symmDiff_self] at this
  exact symmDiff_eq_bot.mp this

/-- Straus's set: the `2 ^ k` points `pt S`, `S ⊆ Fin k`. -/
noncomputable def strausSet (k : ℕ) : Finset (ℝ^k) :=
  (univ : Finset (Finset (Fin k))).map ⟨pt, pt_injective k⟩

theorem mem_strausSet {k : ℕ} {x : ℝ^k} : x ∈ strausSet k ↔ ∃ S, pt S = x := by
  simp [strausSet]

theorem card_strausSet (k : ℕ) : (strausSet k).card = 2 ^ k := by
  simp [strausSet]

theorem isIsoscelesFree (k : ℕ) : ((strausSet k : Finset (ℝ^k)) : Set (ℝ^k)).IsIsoscelesFree := by
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨S, rfl⟩ := mem_strausSet.mp hx
  obtain ⟨T, rfl⟩ := mem_strausSet.mp hy
  obtain ⟨R, rfl⟩ := mem_strausSet.mp hz
  rintro (h | h | h)
  · have := symmDiff_eq_of_dist_eq h
    rw [symmDiff_comm T R] at this
    exact hxz (congrArg pt (symmDiff_left_injective T this))
  · have := symmDiff_eq_of_dist_eq h
    rw [symmDiff_comm T R] at this
    exact hxy (congrArg pt (symmDiff_right_injective R this).symm)
  · have := symmDiff_eq_of_dist_eq h
    rw [symmDiff_comm R S] at this
    exact hyz (congrArg pt (symmDiff_right_injective S this).symm)

theorem distinctDistances_strausSet_le (k : ℕ) : distinctDistances (strausSet k) ≤ 2 ^ k - 1 := by
  classical
  unfold distinctDistances distanceSet
  calc _ ≤ #(((univ : Finset (Finset (Fin k))).erase ∅).image
          fun U => Real.sqrt (weight U)) := by
        apply card_le_card
        intro d hd
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
        obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
        obtain ⟨S, rfl⟩ := mem_strausSet.mp hx
        obtain ⟨T, rfl⟩ := mem_strausSet.mp hy
        refine mem_image.mpr ⟨symmDiff S T, ?_, (dist_pt S T).symm⟩
        refine mem_erase.mpr ⟨fun h => hne ?_, mem_univ _⟩
        rw [symmDiff_eq_bot.mp h]
    _ ≤ #((univ : Finset (Finset (Fin k))).erase ∅) := card_image_le
    _ = 2 ^ k - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Straus: `2 ^ k` points of `ℝ^k` with no isosceles triangle and at most `2 ^ k - 1`
distinct distances. -/
theorem straus : type_of% @_root_.Erdos657.erdos_657.variants.straus := fun k =>
  ⟨strausSet k, card_strausSet k, isIsoscelesFree k, distinctDistances_strausSet_le k⟩

end ErdosSwarm.Erdos657
