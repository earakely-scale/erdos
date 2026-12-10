import ErdosSwarm

/-! Check the two explicit digit tables, the feasible window families at `k = 0, 1, 2`, the
Boolean search facts and the superquadratic corollary. No full search is evaluated. -/

open Finset ErdosSwarm.Erdos28Windows

-- The digit sets are the ones in the task.
example : digits71 = {0, 1, 3, 5, 7, 8, 17, 18, 23, 24, 32, 38, 43, 50, 51, 60} := rfl
example : digits19 = {0, 1, 3, 4, 8, 10, 14} := rfl
example : digits71.card = 16 ∧ digits19.card = 7 := by decide +kernel

-- Both caps are attained: residue 3 has 6 ordered pairs mod 71 and 4 ordered pairs mod 19.
example : (digitResiduePairs 71 digits71 3).card = 6 := by decide +kernel
example : (digitResiduePairs 19 digits19 3).card = 4 := by decide +kernel
example : (digitResiduePairs 71 digits71 0).card = 1 ∧ (digitResiduePairs 19 digits19 0).card = 1 := by
  decide +kernel

-- The inputs to the lift.
example : ∀ r < 71, ∃ d ∈ digits71, ∃ e ∈ digits71, d + e = r := digits71_cover
example : ∀ r < 71, (digitResiduePairs 71 digits71 r).card ≤ 6 := digits71_cap
example : ∀ r < 19, ∃ d ∈ digits19, ∃ e ∈ digits19, d + e = r := digits19_cover
example : ∀ r < 19, (digitResiduePairs 19 digits19 r).card ≤ 4 := digits19_cap

-- k = 0: the window [0, 0] at cap 1.
example : Feasible 0 1 0 := by simpa using feasible_seventyone 0
example : Feasible 0 1 0 := by simpa using feasible_nineteen 0
example : search 0 1 0 = true := by simpa using search_nineteen 0
example : search 0 1 0 = true := by decide

-- k = 1: windows [0, 70] at cap 6 and [0, 18] at cap 4.
example : Feasible 0 6 70 := by simpa using feasible_seventyone 1
example : Feasible 0 4 18 := by simpa using feasible_nineteen 1
example : search 0 6 70 = true := by simpa using search_seventyone 1
example : search 0 4 18 = true := by simpa using search_nineteen 1
-- Independently, the one-digit blocks are the digit sets and have the right counts.
example : digitBlock 71 digits71 1 = digits71 := by decide +kernel
example : ∀ n < 71, 1 ≤ cnt (digitBlock 71 digits71 1) n ∧ cnt (digitBlock 71 digits71 1) n ≤ 6 := by
  decide +kernel

-- k = 2: windows [0, 5040] at cap 36 and [0, 360] at cap 16.
example : Feasible 0 36 5040 := by simpa using feasible_seventyone 2
example : Feasible 0 16 360 := by simpa using feasible_nineteen 2
example : search 0 36 5040 = true := by simpa using search_seventyone 2
example : search 0 16 360 = true := by simpa using search_nineteen 2
-- Independently, the two-digit radix-19 block has 49 elements, covers [0, 360] with at most
-- 16 ordered representations, and attains 16 at 80.
example : (digitBlock 19 digits19 2).card = 49 := by decide +kernel
example : ∀ n < 361, 1 ≤ cnt (digitBlock 19 digits19 2) n ∧ cnt (digitBlock 19 digits19 2) n ≤ 16 := by
  decide +kernel
example : cnt (digitBlock 19 digits19 2) 80 = 16 := by decide +kernel

-- Superquadratic growth of the window length in the cap.
example (K : ℕ) : ∃ B N : ℕ, K * B ^ 2 < N ∧ Feasible 0 B N := exists_feasible_gt_mul_sq K
example (K : ℕ) : ∃ k N : ℕ, K * (4 ^ k) ^ 2 < N ∧ Feasible 0 (4 ^ k) N :=
  exists_feasible_four_pow_gt_mul_sq K
-- At k = 2 already: 5040 > 3 * 36^2.
example : 3 * 36 ^ 2 < 5040 := by norm_num

/-- info: 'ErdosSwarm.Erdos28Windows.digits71_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits71_cap

/-- info: 'ErdosSwarm.Erdos28Windows.feasible_seventyone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feasible_seventyone

/-- info: 'ErdosSwarm.Erdos28Windows.feasible_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feasible_nineteen

/-- info: 'ErdosSwarm.Erdos28Windows.search_nineteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms search_nineteen

/-- info: 'ErdosSwarm.Erdos28Windows.exists_feasible_gt_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_feasible_gt_mul_sq
