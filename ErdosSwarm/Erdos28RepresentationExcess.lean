import ErdosSwarm.Erdos28FourfoldMass

/-!
# Repeated differences and the excess over two ordered representations

For a finite prefix, the sum of its squared representation counts is
determined by the pairs of equal positive differences. The diagonal
contributes one correction for each element of the prefix. Truncating
the excess over two at zero gives a lower bound valid for every set of
naturals, including when its representation counts are unbounded.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open Erdos530Gap (differenceStarts)
open scoped Classical

/-- Sum of the representation counts times their excess over two below a strict cutoff. -/
noncomputable def representationExcessMass (A : Set ℕ) (X : ℕ) : ℕ :=
  ∑ s ∈ range X, sumRep A s * (sumRep A s - 2)

/-- Enlarging the cutoff preserves every term in the excess mass. -/
theorem representationExcessMass_mono (A : Set ℕ) : Monotone (representationExcessMass A) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

/-- Pairs of equal positive differences determine the second representation moment
up to the first moment and one diagonal correction per element of the finite set. -/
theorem four_mul_sum_choose_differenceStarts_add_two_mul_sumRep {S : Finset ℕ} {N : ℕ}
    (hS : S ⊆ range N) :
    4 * (∑ d ∈ Ico 1 N, (differenceStarts S d).card.choose 2) +
        2 * (∑ s ∈ range (2 * N), sumRep (S : Set ℕ) s) =
      (∑ s ∈ range (2 * N), sumRep (S : Set ℕ) s ^ 2) + S.card := by
  let D := S.image (2 * ·)
  let u := strictSumCount S
  let r := sumRep (S : Set ℕ)
  have hD : D ⊆ range (2 * N) := by
    rintro s hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp (hS ha)) (by decide))
  have sum_diagonal (f : ℕ → ℕ) :
      (∑ s ∈ range (2 * N), if s ∈ D then f s else 0) = ∑ a ∈ S, f (2 * a) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hD]
    exact sum_image (fun a _ b _ h => by omega)
  have point (s : ℕ) :
      8 * (u s).choose 2 + (if s ∈ D then 4 * u s else 0) + 2 * r s =
        r s ^ 2 + (if s ∈ D then 1 else 0) := by
    have hr : r s = 2 * u s + if s ∈ D then 1 else 0 := by
      simpa only [D, mem_image] using sumRep_eq_twice_strictSumCount S s
    rw [hr]
    split_ifs <;> nlinarith only [twice_choose_two_add (u s)]
  have total := sum_congr (s₁ := range (2 * N)) rfl (fun s _ => point s)
  simp only [sum_add_distrib, ← mul_sum] at total
  rw [sum_diagonal (fun s => 4 * u s), sum_diagonal (fun _ => 1), ← mul_sum] at total
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at total
  rw [sum_choose_two_differenceStarts_eq hS]
  dsimp only [r, u] at total
  omega

/-- The number of distinct positive differences below `N` bounds the squared
prefix count, with excess representation mass paying for repeated differences. -/
theorem two_mul_prefixCount_sq_le_representationExcessMass (A : Set ℕ) (N : ℕ) :
    2 * (prefixCount A N) ^ 2 ≤
      4 * (N - 1) + 3 * prefixCount A N + representationExcessMass A (2 * N) := by
  let hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  let S := hfin.toFinset
  have hS : S ⊆ range N := fun _ ha => mem_range.mpr (hfin.mem_toFinset.mp ha).2
  have hcard : S.card = prefixCount A N := (Set.ncard_eq_toFinset_card _ hfin).symm
  let r := sumRep (S : Set ℕ)
  have point (s : ℕ) : r s ^ 2 ≤ 2 * r s + sumRep A s * (sumRep A s - 2) := by
    have hle : r s ≤ sumRep A s := by
      simp only [r, sumRep_def]
      apply card_le_card
      intro p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, (hfin.mem_toFinset.mp hp.2.1).1, (hfin.mem_toFinset.mp hp.2.2).1⟩
    calc
      r s ^ 2 ≤ (2 + (r s - 2)) * r s := by rw [sq]; gcongr; omega
      _ = 2 * r s + r s * (r s - 2) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 2)) _
  have weights := sum_le_sum (s := range (2 * N)) fun s _ => point s
  simp only [sum_add_distrib, ← mul_sum, r] at weights
  have energy := four_mul_sum_choose_differenceStarts_add_two_mul_sumRep hS
  have collisions := choose_card_le_sum_collisions hS
  rw [Nat.add_assoc, ← sum_choose_two_differenceStarts_eq hS] at collisions
  have pairs := twice_choose_two_add S.card
  rw [← hcard, representationExcessMass]
  omega

end ErdosSwarm.Erdos28
