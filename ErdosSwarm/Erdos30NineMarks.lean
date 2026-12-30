import ErdosSwarm.Erdos30SearchEight
import ErdosSwarm.Erdos30SearchSeven
import ErdosSwarm.Erdos30SixteenSeventeen

/-!
# Shortest Sidon intervals for one through nine marks

These known finite values are the lengths of optimal Golomb rulers plus one, since
`h N` counts marks in `[1, N]`. The search through 44 excludes nine marks, and the
explicit ruler below fits in `[1, 45]`.
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

theorem nine_le_h_fortyFive : 9 ≤ h 45 := by
  change ({1, 2, 6, 13, 26, 28, 36, 42, 45} : Finset ℕ).card ≤ h 45
  apply card_le_h
  · simp only [IsSidon, Finset.mem_coe]
    decide +kernel
  · decide

theorem h_fortyFive : h 45 = 9 := by
  refine le_antisymm ?_ nine_le_h_fortyFive
  have h44 : h 44 = 8 := h_eq_eight_of_le_fortyFour (by decide) le_rfl
  simpa only [h44] using h_succ_le 44

private theorem isLeast_of_step {M k : ℕ} (hprev : h M = k) (hnext : k + 1 ≤ h (M + 1)) :
    IsLeast {N | k + 1 ≤ h N} (M + 1) := by
  refine ⟨hnext, ?_⟩
  intro N hN
  change k + 1 ≤ h N at hN
  exact Nat.succ_le_of_lt (lt_of_not_ge fun hNM =>
    Nat.not_succ_le_self k (hN.trans ((h_mono hNM).trans hprev.le)))

/-- Each pair gives the number of marks and the least interval size supporting them. -/
theorem isLeast_le_h_table :
    ∀ p ∈ [(1, 1), (2, 2), (3, 4), (4, 7), (5, 12), (6, 18), (7, 26), (8, 35), (9, 45)],
      IsLeast {N | p.1 ≤ h N} p.2 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨isLeast_of_step h_zero h_one.ge,
    isLeast_of_step h_one h_two.ge,
    isLeast_of_step h_three h_four.ge,
    isLeast_of_step h_six four_le_h_seven,
    isLeast_of_step h_eleven five_le_h_twelve,
    isLeast_of_step h_seventeen six_le_h_eighteen,
    isLeast_of_step (h_eq_six_of_le_twentyFive (by decide) le_rfl) seven_le_h_twentySix,
    isLeast_of_step (h_eq_seven_of_le_thirtyFour (by decide) le_rfl) eight_le_h_thirtyFive,
    isLeast_of_step (h_eq_eight_of_le_fortyFour (by decide) le_rfl) nine_le_h_fortyFive⟩

end ErdosSwarm.Erdos30
