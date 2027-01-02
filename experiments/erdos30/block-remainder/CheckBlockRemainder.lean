import ErdosSwarm

/-! Check the block bounds at the empty interval, one full block and one extra mark. -/

open ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

example (m k r : ℕ) : h (m * k + r) ≤ m * h k + h r :=
  h_mul_add_le m k r

example (N : ℕ) : h N ≤ N / 44 * 8 + h (N % 44) :=
  h_le_blocks_fortyFour N

example : h 0 ≤ 0 := by
  have hbound : h 0 ≤ 0 + h 0 := h_le_blocks_fortyFour 0
  exact hbound.trans (by rw [h_zero])

example : h 44 ≤ 8 := by
  have hbound : h 44 ≤ 8 + h 0 := h_le_blocks_fortyFour 44
  exact hbound.trans (by rw [h_zero])

example : h 45 ≤ 9 := by
  have hbound : h 45 ≤ 8 + h 1 := h_le_blocks_fortyFour 45
  exact hbound.trans (by rw [h_one])

#print axioms ErdosSwarm.Erdos30.h_mul_add_le
#print axioms ErdosSwarm.Erdos30.h_le_blocks_fortyFour
