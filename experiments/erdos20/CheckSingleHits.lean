import ErdosSwarm

/-! # Root import checks for the single-hit recurrence and small ranks -/

open ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

example (n : ℕ) (hn : 1 ≤ n) :
    2 * (f (n + 1) 3 - 1) + 2 * (n - 1) ≤ 3 * (n + 1) * (f n 3 - 1) :=
  twice_pred_f_succ_three_le hn

example : 2 * (f 2 3 - 1) ≤ 6 * (f 1 3 - 1) := twice_pred_f_succ_three_le (n := 1) le_rfl
example : f 3 3 ≤ 27 := f_three_three_le_27
example : f 4 3 ≤ 155 := f_four_three_le_of_single_hits
example : f 3 3 ≤ 21 → f 4 3 ≤ 119 := f_four_three_le_119_of_le_21

#print axioms FreeThree.hits_le
#print axioms FreeThree.family_le
#print axioms twice_pred_f_succ_three_le
#print axioms f_three_three_le_27
#print axioms f_four_three_le_of_single_hits
#print axioms f_four_three_le_119_of_le_21
