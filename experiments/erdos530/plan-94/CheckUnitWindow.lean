import ErdosSwarm

/-! Root-import checks for `pot_eq_one_of_unit_window` (a piece of brief G3). -/

open Finset ErdosSwarm.Erdos530Gap94

-- The exact statement from the task.
example {n : ℕ} (c : Nodes n → ℝ) (j : Nodes n)
    (hl : 185 ≤ j.val) (hr : j.val + 185 ≤ n)
    (hc : ∀ k : Nodes n, Nat.dist j.val k.val ≤ 185 → c k = 1) :
    pot c j = 1 :=
  pot_eq_one_of_unit_window c j hl hr hc

-- An application at n = 400, j = 200 with constant unit charges.
example : pot (n := 400) (fun _ => 1) 200 = 1 :=
  pot_eq_one_of_unit_window (n := 400) (fun _ => 1) 200 (by decide) (by decide)
    (fun _ _ => rfl)

-- The same application with `pot` unfolded.
example : ∑ k : Nodes 400, kg (Nat.dist 200 k.val) * 1 = 1 :=
  pot_eq_one_of_unit_window (n := 400) (fun _ => 1) 200 (by decide) (by decide)
    (fun _ _ => rfl)

-- Only the window matters: charges outside distance 185 of node 200 are arbitrary.
example : pot (n := 400) (fun k => if Nat.dist 200 k.val ≤ 185 then 1 else 5) 200 = 1 :=
  pot_eq_one_of_unit_window (n := 400) _ 200 (by decide) (by decide)
    (fun _ hk => if_pos hk)

/-- info: 'ErdosSwarm.Erdos530Gap94.pot_eq_one_of_unit_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pot_eq_one_of_unit_window
