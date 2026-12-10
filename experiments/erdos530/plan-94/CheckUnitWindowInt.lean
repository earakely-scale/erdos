import ErdosSwarm

/-! Root-import checks for the integer unit-window lemmas (a piece of brief G3). -/

open Finset ErdosSwarm.Erdos530Gap94

-- The integer kernel potential at a node whose radius-185 window carries charge `D`.
example {n D : ℕ} (c : Nodes n → ℕ) (j : Nodes n)
    (hl : 185 ≤ j.val) (hr : j.val + 185 ≤ n)
    (hc : ∀ k : Nodes n, Nat.dist j.val k.val ≤ 185 → c k = D) :
    ∑ k : Nodes n, kn (Nat.dist j.val k.val) * c k = kernelDen * D :=
  kc_eq_of_unit_window c j hl hr hc

-- The first conjunct of `IntegerRow` at that node, for any center `i`.
example {n D : ℕ} (c : Nodes n → ℕ) (j : Nodes n)
    (hl : 185 ≤ j.val) (hr : j.val + 185 ≤ n)
    (hc : ∀ k : Nodes n, Nat.dist j.val k.val ≤ 185 → c k = D) (i : ℕ) :
    2 * 82 ^ 2 * kernelDen * D ≤ 2 * 82 ^ 2 * (∑ k : Nodes n, kn (Nat.dist j.val k.val) * c k) +
      320 * D * (82 ^ 2 * kn (Nat.dist j.val i) + (81 - i) ^ 2 * bn (Nat.dist j.val i)) :=
  integer_nodal_of_unit_window c j hl hr hc i

-- The same conjunct in the shape `IntegerRow` gives it, with `Kc` as a beta-redex.
example {n D : ℕ} (c : Nodes n → ℕ) (j : Nodes n)
    (hl : 185 ≤ j.val) (hr : j.val + 185 ≤ n)
    (hc : ∀ k : Nodes n, Nat.dist j.val k.val ≤ 185 → c k = D) (i : ℕ) :
    (fun j : Nodes n => 2 * 82 ^ 2 * kernelDen * D ≤
      2 * 82 ^ 2 * (fun j : Nodes n => ∑ k, kn (Nat.dist j.val k.val) * c k) j +
        320 * D * (82 ^ 2 * kn (Nat.dist j.val i) + (81 - i) ^ 2 * bn (Nat.dist j.val i))) j :=
  integer_nodal_of_unit_window c j hl hr hc i

-- An application at n = 400, j = 200, D = 7 with constant charges 7.
example : ∑ k : Nodes 400, kn (Nat.dist 200 k.val) * (fun _ => 7) k = kernelDen * 7 :=
  kc_eq_of_unit_window (n := 400) (fun _ => 7) 200 (by decide) (by decide) (fun _ _ => rfl)

example (i : ℕ) :
    2 * 82 ^ 2 * kernelDen * 7 ≤
      2 * 82 ^ 2 * (∑ k : Nodes 400, kn (Nat.dist (200 : Nodes 400).val k.val) * 7) +
        320 * 7 * (82 ^ 2 * kn (Nat.dist (200 : Nodes 400).val i) +
          (81 - i) ^ 2 * bn (Nat.dist (200 : Nodes 400).val i)) :=
  integer_nodal_of_unit_window (n := 400) (D := 7) (fun _ => 7) 200 (by decide) (by decide)
    (fun _ _ => rfl) i

/-- info: 'ErdosSwarm.Erdos530Gap94.kc_eq_of_unit_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kc_eq_of_unit_window

/-- info: 'ErdosSwarm.Erdos530Gap94.integer_nodal_of_unit_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integer_nodal_of_unit_window
