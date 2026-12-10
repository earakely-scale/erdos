import ErdosSwarm

/-! # Ordered counts and window endpoints for the interval and progression in Erdős #28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows

example (H d a : ℕ) :
    a ∈ intervalProgression H d ↔ a < d ∨ ∃ k : ℕ, H + k * d = a := Iff.rfl

example {H d n : ℕ} (hd : 1 ≤ d) (hH : 2 * d - 1 ≤ H) (hn : H ≤ n) :
    sumRep (intervalProgression H d) n =
      if 2 * H ≤ n ∧ d ∣ n - 2 * H then (n - 2 * H) / d + 3 else 2 :=
  sumRep_intervalProgression hd hH hn

example {H d : ℕ} (hd : 1 ≤ d) (hH : 2 * d - 1 ≤ H) (t : ℕ) :
    sumRep (intervalProgression H d) (2 * H + t * d) = t + 3 :=
  sumRep_intervalProgression_at hd hH t

example {H d B : ℕ} (hd : 1 ≤ d) (hH : 2 * d - 1 ≤ H) (hB : 2 ≤ B) :
    sumRep (intervalProgression H d) (2 * H + (B - 2) * d) = B + 1 :=
  sumRep_intervalProgression_endpoint hd hH hB

example {H d B N : ℕ} (hd : 1 ≤ d) (hH : 2 * d - 1 ≤ H) (hB : 2 ≤ B)
    (hN : N < 2 * H + (B - 2) * d) : Feasible H B N :=
  feasible_intervalProgression hd hH hB hN

example {H B N : ℕ} (hH : 1 ≤ H) (hB : 2 ≤ B)
    (hN : N < 2 * H + (B - 2) * ((H + 1) / 2)) : Feasible H B N :=
  feasible_of_lt_progression_bound hH hB hN

example {H B N : ℕ} (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : ¬ Feasible H B N) :
    2 * H + (B - 2) * ((H + 1) / 2) ≤ N :=
  progression_bound_le_of_not_feasible hH hB hN

-- At H = d = 1 and cap 2, the target 1 has two orders and 2 adds the diagonal (1,1).
example : Feasible 1 2 0 := feasible_intervalProgression (d := 1) (by decide) (by decide)
  (by decide) (by decide)
example : Feasible 1 2 1 := feasible_of_lt_progression_bound (by decide) (by decide) (by decide)
example : sumRep (intervalProgression 1 1) 1 = 2 := by
  rw [sumRep_intervalProgression (by decide) (by decide) (by decide)]
  decide
example : sumRep (intervalProgression 1 1) 2 = 3 :=
  sumRep_intervalProgression_endpoint (B := 2) (by decide) (by decide) (by decide)

-- Even H rounds the step down to 2 at H = 4.
example : Feasible 4 4 11 := feasible_of_lt_progression_bound (by decide) (by decide) (by decide)

-- At H = 5, d = 3, cap 4, the window through 15 works. The counts at 15 and 16
-- are respectively 2 and 5. The progression pairs at 16 are (5,11), (8,8), (11,5).
example : Feasible 5 4 15 := feasible_of_lt_progression_bound (by decide) (by decide) (by decide)
example : sumRep (intervalProgression 5 3) 13 = 4 :=
  sumRep_intervalProgression_at (by decide) (by decide) 1
example : sumRep (intervalProgression 5 3) 15 = 2 := by
  rw [sumRep_intervalProgression (by decide) (by decide) (by decide)]
  decide
example : sumRep (intervalProgression 5 3) 16 = 5 :=
  sumRep_intervalProgression_endpoint (B := 4) (by decide) (by decide) (by decide)

-- Enumerate the same two targets directly on the finite prefix through 16.
example : cnt {0, 1, 2, 5, 8, 11, 14} 15 = 2 ∧ cnt {0, 1, 2, 5, 8, 11, 14} 16 = 5 := by
  decide

-- The finite search finds another witness through 16.
example : Feasible 5 4 16 := (search_iff 5 4 16).mp (by decide)

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_intervalProgression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumRep_intervalProgression

/-- info: 'ErdosSwarm.Erdos28Windows.feasible_intervalProgression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feasible_intervalProgression

/--
info: 'ErdosSwarm.Erdos28Windows.progression_bound_le_of_not_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms progression_bound_le_of_not_feasible
