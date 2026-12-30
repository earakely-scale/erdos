import ErdosSwarm.Erdos30Lower

/-!
# Erdős Problem 30: plateaus and values of `h`

`h` has arbitrarily long plateaus, arbitrarily far out (`frequently_h_add_eq`), and takes every
natural number as a value (`exists_h_eq`).

Both are elementary. If `h (N + k) ≠ h N` for all `N ≥ a`, then `h` gains at least `1` on every
step of length `k` from `a` on, so it grows linearly, against `h N * (h N - 1) ≤ 2 * (N - 1)`.
Every value is taken because `h 0 = 0`, `h` is unbounded and `h (N + 1) ≤ h N + 1`.
Neither statement bears on the error term asked about in Problem 30.
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- For every length `k` there are arbitrarily large `N` with `h (N + k) = h N`. -/
theorem frequently_h_add_eq (k : ℕ) : ∃ᶠ N : ℕ in Filter.atTop, h (N + k) = h N := by
  rw [Filter.frequently_atTop]
  by_contra! hne
  obtain ⟨a, ha⟩ := hne
  have grow : ∀ j : ℕ, j ≤ h (a + j * k) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hle : h (a + j * k) ≤ h (a + j * k + k) := h_mono (Nat.le_add_right _ _)
      have hlt := lt_of_le_of_ne hle (ha _ (Nat.le_add_right _ _)).symm
      rw [show a + (j + 1) * k = a + j * k + k by ring]
      omega
  have hj := grow (4 * k + 2 * a + 4)
  have hmul := (Nat.mul_le_mul hj (Nat.sub_le_sub_right hj 1)).trans
    (h_mul_pred_le (a + (4 * k + 2 * a + 4) * k))
  have hsub : 2 * (a + (4 * k + 2 * a + 4) * k - 1) ≤ 2 * (a + (4 * k + 2 * a + 4) * k) := by
    omega
  rw [show 4 * k + 2 * a + 4 - 1 = 4 * k + 2 * a + 3 by omega] at hmul
  nlinarith [hmul.trans hsub]

/-- Every natural number is a value of `h`. -/
theorem exists_h_eq (k : ℕ) : ∃ N, h N = k := by
  obtain ⟨M, hM⟩ := (tendsto_h_atTop.eventually_ge_atTop k).exists
  induction M with
  | zero => exact ⟨0, by rw [h_zero] at hM ⊢; omega⟩
  | succ M ih =>
    by_cases hk : k ≤ h M
    · exact ih hk
    · exact ⟨M + 1, le_antisymm ((h_succ_le M).trans (by omega)) hM⟩

end ErdosSwarm.Erdos30
