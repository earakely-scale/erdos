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

/-- A difference with `d` starts contributes enough collisions to pay for
its linear weight at multiplicity `k`. Equality holds at `d = k` and `d = k+1`. -/
theorem mul_le_choose_two_add_choose_succ (k d : ℕ) :
    k * d ≤ d.choose 2 + (k + 1).choose 2 := by
  have hprod : 0 ≤ ((d : ℤ) - k) * ((d : ℤ) - k - 1) := by
    rcases le_or_gt d k with h | h
    · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
    · apply mul_nonneg <;> omega
  have hd := twice_choose_two_add d
  have hk := twice_choose_two_add (k + 1)
  zify at hd hk ⊢
  nlinarith only [hprod, hd, hk]

/-- The weighted excess of the ambient set pays for the repeated differences
of any finite subset of the prefix, up to one diagonal per element. -/
theorem four_mul_sum_choose_differenceStarts_le_excessMass {A : Set ℕ} {S : Finset ℕ} {N : ℕ}
    (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A) :
    4 * (∑ d ∈ Ico 1 N, (differenceStarts S d).card.choose 2) ≤
      representationExcessMass A (2 * N) + S.card := by
  let r := sumRep (S : Set ℕ)
  have point (s : ℕ) : r s ^ 2 ≤ 2 * r s + sumRep A s * (sumRep A s - 2) := by
    have hle : r s ≤ sumRep A s := by
      simp only [r, sumRep_def]
      apply card_le_card
      intro p hp
      simp only [mem_filter] at hp ⊢
      exact ⟨hp.1, hA hp.2.1, hA hp.2.2⟩
    calc
      r s ^ 2 ≤ (2 + (r s - 2)) * r s := by rw [sq]; gcongr; omega
      _ = 2 * r s + r s * (r s - 2) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 2)) _
  have weights := sum_le_sum (s := range (2 * N)) fun s _ => point s
  simp only [sum_add_distrib, ← mul_sum, r] at weights
  have energy := four_mul_sum_choose_differenceStarts_add_two_mul_sumRep hS
  unfold representationExcessMass
  omega

/-- Each integer multiplicity gives a bound for the squared prefix count.
There are `N - 1` available positive differences in the strict prefix. -/
theorem mul_prefixCount_sq_le_representationExcessMass (A : Set ℕ) (N k : ℕ) :
    2 * k * (prefixCount A N) ^ 2 ≤ 2 * k * (k + 1) * (N - 1) +
      (2 * k + 1) * prefixCount A N + representationExcessMass A (2 * N) := by
  let hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  let S := hfin.toFinset
  have hS : S ⊆ range N := fun _ ha => mem_range.mpr (hfin.mem_toFinset.mp ha).2
  have hA : (S : Set ℕ) ⊆ A := fun _ ha => (hfin.mem_toFinset.mp ha).1
  have hcard : S.card = prefixCount A N := (Set.ncard_eq_toFinset_card _ hfin).symm
  have hdiff := sum_le_sum (s := Ico 1 N) fun d _ =>
    mul_le_choose_two_add_choose_succ k (differenceStarts S d).card
  simp only [← mul_sum, sum_card_differenceStarts_eq_choose hS, sum_add_distrib, sum_const,
    Nat.card_Ico, nsmul_eq_mul] at hdiff
  rw [← hcard]
  nlinarith only [Nat.mul_le_mul_left 4 hdiff, four_mul_sum_choose_differenceStarts_le_excessMass hS hA,
    congrArg (fun x => 2 * k * x) (twice_choose_two_add S.card),
    congrArg (fun x => 2 * (N - 1) * x) (twice_choose_two_add (k + 1))]

/-- The number of distinct positive differences below `N` bounds the squared
prefix count, with excess representation mass paying for repeated differences. -/
theorem two_mul_prefixCount_sq_le_representationExcessMass (A : Set ℕ) (N : ℕ) :
    2 * (prefixCount A N) ^ 2 ≤
      4 * (N - 1) + 3 * prefixCount A N + representationExcessMass A (2 * N) := by
  simpa using mul_prefixCount_sq_le_representationExcessMass A N 1

end ErdosSwarm.Erdos28
