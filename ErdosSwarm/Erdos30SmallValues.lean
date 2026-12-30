import ErdosSwarm.Erdos30

/-!
# Exact values of `h N` for `12 ≤ N ≤ 15`, `18 ≤ N ≤ 21`, `26 ≤ N ≤ 28` and `35 ≤ N ≤ 36`

The lower bounds come from the Golomb rulers `{1, 2, 5, 11, 13, 18}`,
`{1, 2, 5, 11, 19, 24, 26}` and `{1, 2, 5, 10, 16, 23, 33, 35}` (and `{1, 2, 5, 10, 12}` for
five marks), carried upwards by monotonicity. The upper bounds are the difference count:
`k + 1` marks have `(k + 1).choose 2` distinct positive differences, all below `N`.
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- The Sidon set `{1, 2, 5, 11, 13, 18}` gives a six-element witness in `[1, 18]`. -/
theorem six_le_h_eighteen : 6 ≤ h 18 := by
  change ({1, 2, 5, 11, 13, 18} : Finset ℕ).card ≤ h 18
  apply card_le_h
  · simp only [IsSidon, Finset.mem_coe]
    decide +kernel
  · decide

/-- The Sidon set `{1, 2, 5, 11, 19, 24, 26}` gives a seven-element witness in `[1, 26]`. -/
theorem seven_le_h_twentySix : 7 ≤ h 26 := by
  change ({1, 2, 5, 11, 19, 24, 26} : Finset ℕ).card ≤ h 26
  apply card_le_h
  · simp only [IsSidon, Finset.mem_coe]
    decide +kernel
  · decide

/-- The Sidon set `{1, 2, 5, 10, 16, 23, 33, 35}` gives an eight-element witness in `[1, 35]`. -/
theorem eight_le_h_thirtyFive : 8 ≤ h 35 := by
  change ({1, 2, 5, 10, 16, 23, 33, 35} : Finset ℕ).card ≤ h 35
  apply card_le_h
  · simp only [IsSidon, Finset.mem_coe]
    decide +kernel
  · decide

theorem h_eq_five {N : ℕ} (h12 : 12 ≤ N) (h15 : N ≤ 15) : h N = 5 :=
  le_antisymm (h_le_of_lt_choose_two (by simp [Nat.choose]; omega))
    (h_twelve ▸ h_mono h12)

theorem h_eq_six {N : ℕ} (h18 : 18 ≤ N) (h21 : N ≤ 21) : h N = 6 :=
  le_antisymm (h_le_of_lt_choose_two (by simp [Nat.choose]; omega))
    (six_le_h_eighteen.trans (h_mono h18))

theorem h_eq_seven {N : ℕ} (h26 : 26 ≤ N) (h28 : N ≤ 28) : h N = 7 :=
  le_antisymm (h_le_of_lt_choose_two (by simp [Nat.choose]; omega))
    (seven_le_h_twentySix.trans (h_mono h26))

theorem h_eq_eight {N : ℕ} (h35 : 35 ≤ N) (h36 : N ≤ 36) : h N = 8 :=
  le_antisymm (h_le_of_lt_choose_two (by simp [Nat.choose]; omega))
    (eight_le_h_thirtyFive.trans (h_mono h35))

end ErdosSwarm.Erdos30
