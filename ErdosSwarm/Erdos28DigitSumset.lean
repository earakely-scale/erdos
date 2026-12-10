import ErdosSwarm.Erdos28DigitPolynomialGrowth

/-!
# Sumsets of radix digit families for Erdős Problem 28

Adding two equally long digit blocks pairs their digits position by position. If the
alphabet contains zero, leading zeros allow the same description for the infinite family.
When every digit sum is below the radix, distinct words of length `k` over `D + D` give
distinct sums below `q ^ k`. A missing digit therefore gives a sumset of density zero,
and coverage of every digit gives all natural numbers.
-/

namespace ErdosSwarm.Erdos28Windows

open Finset
open scoped Pointwise

/-- The sum of two length-`k` blocks is the block formed from their digit sums. -/
theorem digitBlock_add_self (q : ℕ) (D : Finset ℕ) (k : ℕ) :
    digitBlock q D k + digitBlock q D k = digitBlock q (D + D) k := by
  induction k with
  | zero => simp [digitBlock]
  | succ k ih =>
    simp only [digitBlock]
    rw [← ih]
    exact image₂_image₂_image₂_comm fun (a d b e : ℕ) =>
      show (q * a + d) + (q * b + e) = q * (a + b) + (d + e) by ring

/-- With leading zeros available, the sumset of the family is the family over `D + D`. -/
theorem digitFamily_add_self_eq_digitFamily (q : ℕ) {D : Finset ℕ} (h0 : 0 ∈ D) :
    digitFamily q D + digitFamily q D = digitFamily q (D + D) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    refine Set.mem_iUnion.mpr ⟨max i j, ?_⟩
    change a + b ∈ digitBlock q (D + D) (max i j)
    rw [← digitBlock_add_self]
    exact add_mem_add (digitBlock_mono h0 (le_max_left i j) hi)
      (digitBlock_mono h0 (le_max_right i j) hj)
  · apply Set.iUnion_subset
    intro k
    rw [← digitBlock_add_self, coe_add]
    have hsub := Set.subset_iUnion (fun i => (digitBlock q D i : Set ℕ)) k
    exact Set.add_subset_add hsub hsub

/-- The prefix of a digit family below `q ^ k` has one element for each length-`k` word. -/
theorem ncard_digitFamily_inter_Iio_pow {q : ℕ} {T : Finset ℕ} (hq : 0 < q)
    (h0 : 0 ∈ T) (hT : T ⊆ range q) (k : ℕ) :
    (digitFamily q T ∩ Set.Iio (q ^ k)).ncard = T.card ^ k := by
  have hblock : digitFamily q T ∩ Set.Iio (q ^ k) = (digitBlock q T k : Set ℕ) := by
    ext n
    constructor
    · rintro ⟨hn, hlt⟩
      exact (mem_digitFamily_iff_mem_digitBlock_of_lt hq h0 hlt).mp hn
    · intro hn
      exact ⟨Set.mem_iUnion.mpr ⟨k, hn⟩, mem_range.mp (digitBlock_subset_range hT k hn)⟩
  rw [hblock, Set.ncard_coe_finset, card_digitBlock hT]

/-- Without carries the sumset occupies exactly `|D + D| ^ k` places below `q ^ k`. -/
theorem ncard_digitFamily_add_self_inter_Iio_pow {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (k : ℕ) :
    ((digitFamily q D + digitFamily q D) ∩ Set.Iio (q ^ k)).ncard = (D + D).card ^ k := by
  rw [digitFamily_add_self_eq_digitFamily q h0]
  apply ncard_digitFamily_inter_Iio_pow (by omega)
  · simpa only [add_zero] using add_mem_add h0 h0
  · simpa only [add_subset_iff, mem_range] using hnc

/-- A missing digit sum gives natural density zero when digit addition has no carries. -/
theorem hasDensity_zero_digitFamily_add_self_of_missing_digit {q r : ℕ} {D : Finset ℕ}
    (hq : 1 < q) (h0 : 0 ∈ D) (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q)
    (hr : r < q) (hmiss : r ∉ D + D) : (digitFamily q D + digitFamily q D).HasDensity 0 := by
  have hT : D + D ⊆ range q := by simpa only [add_subset_iff, mem_range] using hnc
  have hcard : (D + D).card < q := by
    rw [← card_range q]
    exact card_lt_card ((ssubset_iff_of_subset hT).mpr ⟨r, mem_range.mpr hr, hmiss⟩)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine hasDensity_zero_of_radix_bound hq (C := 1) (ρ := (D + D).card / (q : ℝ))
    zero_le_one (by positivity) ((div_lt_one hqpos).mpr (by exact_mod_cast hcard)) fun k => ?_
  rw [ncard_digitFamily_add_self_inter_Iio_pow hq h0 hnc, Nat.cast_pow, one_mul,
    mul_div_cancel₀ _ hqpos.ne']

/-- Covering the digit range by ordinary sums covers every natural number. -/
theorem digitFamily_add_self_eq_univ_of_range_subset {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hcover : range q ⊆ D + D) : digitFamily q D + digitFamily q D = Set.univ :=
  digitFamily_add_self hq fun _ hr => Finset.mem_add.mp (hcover (mem_range.mpr hr))

end ErdosSwarm.Erdos28Windows
