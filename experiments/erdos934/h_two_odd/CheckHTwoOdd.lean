import ErdosSwarm

/-!
# Odd-degree five-cycle bounds for the distance-two threshold

The specialization at degree one checks the case where three cycle classes are empty.
The specialization at degree seven uses the 58-edge witness.
-/

open Erdos934 ErdosSwarm.Erdos934

example : ∀ k : ℕ, 5 * k ^ 2 + 4 * k + 2 ≤ h 2 (2 * k + 1) := h_two_ge_odd

example : ∀ d : ℕ, Odd d → 5 * d ^ 2 + 5 ≤ 4 * h 2 d + 2 * d :=
  fun _ => four_mul_h_two_ge_of_odd

example : 2 ≤ h 2 1 := h_two_ge_odd 0
example : 59 ≤ h 2 7 := h_two_ge_odd 3

example : (blowC5Odd 3).edgeSet.ncard = 58 := blowC5Odd_ncard_edgeSet 3

/-- info: 'ErdosSwarm.Erdos934.h_two_ge_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.h_two_ge_odd

/--
info: 'ErdosSwarm.Erdos934.four_mul_h_two_ge_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos934.four_mul_h_two_ge_of_odd
