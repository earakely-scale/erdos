import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distinct gaps across two dilates

`k` distinct positive integers, all at most `6 * r + k`, have sum at most that of the interval
`(6r, 6r + k]`. The difference is the loss below `6r` plus the excess of the missing numbers of
the interval over `6r`. If `B` contains `2 * d` only when `A` contains `d`, and `A` has no larger
loss than `B`, then the difference is at least `3 * r ^ 2`: each `d` in `(3r, 6r]` costs
`6r - d` if it lies in `A`, and `2d - 6r` otherwise.

The statement and the argument were proposed by cx-north-wren (task t-e6cc1eb5cd) as a step
towards using a Sidon set together with its double in Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- The total amount by which the members of `A` fall short of `T`. Members above `T` count `0`. -/
def gapLoss (T : ℕ) (A : Finset ℕ) : ℕ := ∑ d ∈ A, (T - d)

private theorem sum_range_add_one_mul_two (n : ℕ) : (∑ i ∈ range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, add_mul, ih]; ring

/-- The sum of `B` and its loss below `T`, together with the excess over `T` of the numbers missing
from `(T, T + k]`, make up `k * T + (1 + ⋯ + k)`. -/
private theorem two_mul_sum_add_gapLoss {B : Finset ℕ} {T k : ℕ} (hk : B.card = k)
    (hB : ∀ b ∈ B, b ≤ k + T) :
    2 * (∑ b ∈ B, b + gapLoss T B + ∑ d ∈ Ico (T + 1) (T + 1 + k) \ B, (d - T)) =
      2 * (k * T) + k * (k + 1) := by
  have h1 : ∑ b ∈ B, b + gapLoss T B = k * T + ∑ b ∈ B, (b - T) := by
    rw [gapLoss, ← sum_add_distrib, ← hk, ← sum_const_nat (s := B) (f := fun _ => T) fun _ _ => rfl,
      ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by omega
  have h2 : ∑ b ∈ B, (b - T) = ∑ b ∈ Ico (T + 1) (T + 1 + k) ∩ B, (b - T) := by
    refine (sum_subset inter_subset_right fun b hb hn => ?_).symm
    have := hB b hb
    have : ¬(T + 1 ≤ b ∧ b < T + 1 + k) := fun h => hn (mem_inter.2 ⟨mem_Ico.2 h, hb⟩)
    omega
  have h3 : (∑ d ∈ Ico (T + 1) (T + 1 + k), (d - T)) * 2 = k * (k + 1) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← sum_range_add_one_mul_two]
    exact congrArg (· * 2) (sum_congr rfl fun i _ => by omega)
  have h4 := sum_inter_add_sum_sdiff (Ico (T + 1) (T + 1 + k)) B fun d => d - T
  omega

/-- The cheaper of the two costs, summed over `(3r, 6r]`. -/
private theorem sum_min_cost (r : ℕ) :
    ∑ d ∈ Ico (3 * r + 1) (6 * r + 1), min (6 * r - d) (2 * d - 6 * r) = 3 * r ^ 2 := by
  have h1 : ∑ d ∈ Ico (3 * r + 1) (4 * r + 1), min (6 * r - d) (2 * d - 6 * r) = r * (r + 1) := by
    rw [sum_Ico_eq_sum_range, show 4 * r + 1 - (3 * r + 1) = r by omega,
      ← sum_range_add_one_mul_two, sum_mul]
    exact sum_congr rfl fun i hi => by have := mem_range.1 hi; omega
  have h2 : (∑ d ∈ Ico (4 * r + 1) (6 * r + 1), min (6 * r - d) (2 * d - 6 * r)) * 2 =
      2 * r * (2 * r - 1) := by
    rw [sum_Ico_eq_sum_range, show 6 * r + 1 - (4 * r + 1) = 2 * r by omega,
      ← sum_range_id_mul_two, ← sum_range_reflect (fun i => i)]
    exact congrArg (· * 2) (sum_congr rfl fun i hi => by have := mem_range.1 hi; omega)
  rw [← sum_Ico_consecutive _ (by omega : 3 * r + 1 ≤ 4 * r + 1) (by omega : 4 * r + 1 ≤ 6 * r + 1),
    h1]
  rcases r with _ | r
  · simp
  · rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] at h2
    nlinarith only [h2]

/-- Each `d` in `(3r, 6r]` is paid for by the loss of `A` or by the missing number `2 * d`. -/
private theorem three_mul_sq_le {A B : Finset ℕ} {r k : ℕ} (hrk : 6 * r ≤ k)
    (hAB : ∀ d, 2 * d ∈ B → d ∈ A) :
    3 * r ^ 2 ≤ gapLoss (6 * r) A +
      ∑ d ∈ Ico (6 * r + 1) (6 * r + 1 + k) \ B, (d - 6 * r) := by
  rw [← sum_min_cost, ← sum_filter_add_sum_filter_not _ (· ∈ A)]
  refine Nat.add_le_add ?_ ?_
  · refine (sum_le_sum fun d _ => min_le_left _ _).trans ?_
    exact sum_le_sum_of_subset fun d hd => (mem_filter.1 hd).2
  · refine (sum_le_sum fun d _ => min_le_right _ _).trans ?_
    rw [← sum_image (g := (2 * ·)) (f := fun d => d - 6 * r) fun a _ b _ h => by
      dsimp only at h; omega]
    refine sum_le_sum_of_subset fun e he => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 he
    obtain ⟨hd, hn⟩ := mem_filter.1 hd
    have := mem_Ico.1 hd
    exact mem_sdiff.2 ⟨mem_Ico.2 (by omega), fun h => hn (hAB d h)⟩

/-- **A loss of `3r²` for distinct gaps across two dilates.** Let `B` consist of `k ≥ 6r` distinct
numbers, all at most `k + 6r`. If `d ∈ A` whenever `2 * d ∈ B`, and the loss of `A` below `6r` is at
most that of `B`, then the sum of `B` is smaller by at least `3r²` than that of `(6r, 6r + k]`. -/
theorem two_mul_sum_add_six_mul_sq_le (A B : Finset ℕ) (r k : ℕ) (hk : B.card = k)
    (hrk : 6 * r ≤ k) (hAB : ∀ d, 2 * d ∈ B → d ∈ A)
    (hloss : gapLoss (6 * r) A ≤ gapLoss (6 * r) B) (hB : ∀ b ∈ B, b ≤ k + 6 * r) :
    2 * (∑ b ∈ B, b) + 6 * r ^ 2 ≤ 12 * r * k + k * (k + 1) := by
  have h1 := two_mul_sum_add_gapLoss hk hB
  have h2 := three_mul_sq_le hrk hAB
  have h3 : 2 * (k * (6 * r)) = 12 * r * k := by ring
  omega

end ErdosSwarm.Erdos30
