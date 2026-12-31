import ErdosSwarm.Erdos30GapLoss

/-!
# Counting short gaps from the change in loss

Raising the threshold from `T` to `T + 1` adds one unit of loss for each gap at most `T`,
including gaps of length exactly `T`. This finite identity applies to any set of gap lengths.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- The increase in loss counts the gaps at or below the old threshold. -/
theorem gapLoss_succ (T : ℕ) (A : Finset ℕ) :
    gapLoss (T + 1) A = gapLoss T A + (A.filter (· ≤ T)).card := by
  rw [gapLoss, gapLoss, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun d _ => by split <;> omega

/-- Increasing the threshold can only increase the total loss. -/
theorem monotone_gapLoss (A : Finset ℕ) : Monotone (fun T => gapLoss T A) := by
  apply monotone_nat_of_le_succ
  intro T
  rw [gapLoss_succ]
  exact Nat.le_add_right _ _

end ErdosSwarm.Erdos30
