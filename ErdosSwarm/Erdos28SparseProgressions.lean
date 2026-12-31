import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Sets sparse in every progression suffice for Erdős Problem 28

If every ordered representation count of `A` is at most `B`, then `#S * #T ≤ B * #(S + T)`
for finite `S, T ⊆ A`. Taking `S = T` to be the part of `A` in a progression of length `L`,
whose sumset lies in a progression of length `2 * L`, gives at most `√(2 * B * L)` elements
of `A` there, uniformly in the start and the step. A set with unbounded counts satisfies the
conclusion of Erdős Problem 28 already, so the problem is equivalent to its restriction to
sets with such a uniform square-root bound in all progressions.

This is only a reformulation. It does not decide Erdős Problem 28.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- If all ordered representation counts of `A` are at most `B`, then each element of `S + T`
comes from at most `B` pairs in `S ×ˢ T`, for finite `S, T ⊆ A`. -/
theorem card_mul_card_le_mul_card_add {A : Set ℕ} {B : ℕ} (hB : ∀ n, sumRep A n ≤ B)
    {S T : Finset ℕ} (hS : (S : Set ℕ) ⊆ A) (hT : (T : Set ℕ) ⊆ A) :
    #S * #T ≤ B * #(S + T) := by
  classical
  rw [← card_product]
  refine card_le_mul_card_image_of_maps_to (f := fun p : ℕ × ℕ => p.1 + p.2)
    (fun p hp => add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2) B fun n _ => ?_
  refine le_trans (card_le_card fun p hp => ?_) ((sumRep_def A n).symm.trans_le (hB n))
  obtain ⟨hp, hsum⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_antidiagonal.mpr hsum,
    hS (mem_product.mp hp).1, hT (mem_product.mp hp).2⟩

open Classical in
/-- A set with ordered representation counts at most `B` has at most `√(2 * B * L)` elements
in any progression of length `L`. -/
theorem card_progression_sq_le {A : Set ℕ} {B : ℕ} (hB : ∀ n, sumRep A n ≤ B)
    (a L : ℕ) {d : ℕ} (hd : 0 < d) :
    #((range L).filter fun i => a + i * d ∈ A) ^ 2 ≤ 2 * B * L := by
  set I := (range L).filter fun i => a + i * d ∈ A
  set S := I.image fun i => a + i * d
  have hcard : #S = #I := card_image_of_injective _ fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hS : (S : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    exact (mem_filter.mp hi).2
  -- Sums of two terms lie in a progression of length `2 * L`.
  have hsum : S + S ⊆ (range (2 * L)).image fun k => 2 * a + k * d := by
    intro x hx
    obtain ⟨_, hy, _, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    have hi := mem_range.mp (mem_filter.mp hi).1
    have hj := mem_range.mp (mem_filter.mp hj).1
    exact mem_image.mpr ⟨i + j, mem_range.mpr (by omega), by ring⟩
  calc #I ^ 2 = #S * #S := by rw [hcard, sq]
    _ ≤ B * #(S + S) := card_mul_card_le_mul_card_add hB hS hS
    _ ≤ B * (2 * L) := Nat.mul_le_mul_left B
      ((card_le_card hsum).trans (card_image_le.trans (card_range _).le))
    _ = 2 * B * L := by ring

/-- Unbounded ordered representation counts have infinite limsup, since the count at `n` is
at most `n + 1`. -/
private theorem limsup_sumRep_eq_top_of_unbounded {A : Set ℕ}
    (hA : ∀ B, ∃ n, B < sumRep A n) :
    limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  classical
  by_contra hne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
  have hlt : limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop < ((k + 1 : ℕ) : ℕ∞) := by
    rw [← hk]
    exact_mod_cast Nat.lt_succ_self k
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt)
  obtain ⟨n, hn⟩ := hA (N + k + 1)
  have hle : sumRep A n ≤ n + 1 := by
    rw [sumRep_def]
    exact (card_filter_le _ _).trans (Nat.card_antidiagonal n).le
  have hsmall : sumRep A n < k + 1 := by exact_mod_cast hN n (by omega)
  omega

open Classical in
/-- The exact Formal Conjectures statement of Erdős #28 is equivalent to its restriction to
sets with at most `√(C * L)` elements in every progression of length `L`, for some `C`
depending only on the set. -/
theorem erdos_28_iff_sparse_in_progressions :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, (A + A)ᶜ.Finite →
        (∃ C : ℕ, ∀ a d L : ℕ, 0 < d →
          #((range L).filter fun i => a + i * d ∈ A) ^ 2 ≤ C * L) →
        limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  constructor
  · exact fun h A hA _ => h A hA
  · intro h A hA
    by_cases hB : ∃ B, ∀ n, sumRep A n ≤ B
    · obtain ⟨B, hB⟩ := hB
      exact h A hA ⟨2 * B, fun a d L hd => card_progression_sq_le hB a L hd⟩
    · push Not at hB
      exact limsup_sumRep_eq_top_of_unbounded hB

end ErdosSwarm.Erdos28
