import ErdosSwarm.Erdos30SearchEight

/-!
# Sidon bounds for repeated intervals with a remainder
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- Split the interval into `m` blocks of length `k` and a final interval of length `r`. -/
theorem h_mul_add_le (m k r : ℕ) : h (m * k + r) ≤ m * h k + h r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul, add_right_comm, add_right_comm (m * h k)]
    exact (h_add_le _ _).trans (Nat.add_le_add_right ih _)

/-- Each full block of 44 contributes at most eight marks. -/
theorem h_le_blocks_fortyFour (N : ℕ) : h N ≤ N / 44 * 8 + h (N % 44) := by
  have h44 : h 44 = 8 := h_eq_eight_of_le_fortyFour (by decide) le_rfl
  simpa only [Nat.mul_comm (N / 44) 44, Nat.div_add_mod, h44] using
    h_mul_add_le (N / 44) 44 (N % 44)

end ErdosSwarm.Erdos30
