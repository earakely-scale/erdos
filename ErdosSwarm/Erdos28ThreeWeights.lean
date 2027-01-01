import ErdosSwarm.Erdos28RepresentationExcess

/-!
# Three triangular weights for repeated differences

For a difference with multiplicity D, its j-th occurrence costs j−1
in the collision count. Charging m times that cost leaves a positive
remainder at most for the first three occurrences.
-/

namespace ErdosSwarm.Erdos28

open Finset Erdos530Gap

/-- The remainder after charging collisions at rate m per collision. -/
theorem three_weight_le (m d D : ℕ) :
    (3*m-d)*D ≤ (3*m-d) + (2*m-d) + (m-d) + m * D.choose 2 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_succ, mul_add m D, show Nat.succ 1 = 2 by rfl]
    by_cases h : 3 ≤ D
    · have h' := Nat.mul_le_mul_left m h
      omega
    · rcases (show D = 0 ∨ D = 1 ∨ D = 2 by omega) with rfl | rfl | rfl <;>
        norm_num [Nat.choose] <;> omega

theorem card_interval_difference_starts (H d : ℕ) :
    (differenceStarts (range H) d).card = H-d := by
  have e : differenceStarts (range H) d = range (H-d) := by
    ext a
    simp only [differenceStarts,mem_filter,mem_range]
    omega
  rw [e,card_range]

private theorem triangle_sum_le (H N : ℕ) :
    2 * ∑ d ∈ Ico 1 N, (H-d) ≤ H^2 := by
  have h := sum_card_differenceStarts_eq_choose (Subset.refl (range H))
  simp only [card_range, card_interval_difference_starts] at h
  have e : (∑ d ∈ Ico 1 (min N H), (H-d)) = ∑ d ∈ Ico 1 N, (H-d) := by
    apply sum_subset (Ico_subset_Ico_right (min_le_left N H))
    intro d hd hd'
    simp only [mem_Ico,lt_min_iff] at hd hd'
    omega
  rw [← e]
  have b : (∑ d ∈ Ico 1 (min N H), (H-d)) ≤ H.choose 2 :=
    (sum_le_sum_of_subset (Ico_subset_Ico_right (min_le_right N H))).trans_eq h
  have := twice_choose_two_add H
  omega

/-- Three weights of widths m, 2m and 3m bound the total cost by
the weighted representation excess and a diagonal correction. -/
theorem three_weight_difference_le {A : Set ℕ} {S : Finset ℕ} {N : ℕ}
    (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A) (m : ℕ) :
    4 * (∑ d ∈ Ico 1 N, (3*m-d) * (differenceStarts S d).card) ≤
      28*m^2 + m * (representationExcessMass A (2*N) + S.card) := by
  have h := sum_le_sum (s := Ico 1 N) fun d _ =>
    three_weight_le m d (differenceStarts S d).card
  simp only [sum_add_distrib, ← mul_sum] at h
  nlinarith only [h, triangle_sum_le (3*m) N, triangle_sum_le (2*m) N, triangle_sum_le m N,
    Nat.mul_le_mul_left m (four_mul_sum_choose_differenceStarts_le_excessMass hS hA)]

end ErdosSwarm.Erdos28
