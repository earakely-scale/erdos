import ErdosSwarm

/-! # First impossible finite representation windows for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows

-- The predicate is the displayed one: a subset of `{0, …, N}` with `1 ≤ sumRep ≤ B` on `[H, N]`.
example (H B N : ℕ) : Feasible H B N ↔ ∃ S ⊆ Finset.range (N + 1), ∀ n, H ≤ n → n ≤ N →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ B := Iff.rfl

-- The search is correct for all `H`, `B` and `N`.
example (H B N : ℕ) : search H B N = true ↔ Feasible H B N := search_iff H B N

-- `H > N`: the window is empty, so even cap `0` is feasible, and the search agrees.
example : search 10 0 5 = true := by decide +kernel
example : Feasible 10 0 5 := (search_iff 10 0 5).mp (by decide +kernel)
example (H B N : ℕ) (h : N < H) : search H B N = true := (search_iff H B N).mpr (feasible_of_lt h B)
-- `H = N`: cap `0` is infeasible on a nonempty window, and the search agrees.
example : search 3 0 3 = false := by decide +kernel

-- At cap one the general criterion agrees with the search on every window.
example (H N : ℕ) : search H 1 N = true ↔ N < H ∨ (N = H ∧ Even H) :=
  (search_iff H 1 N).trans (feasible_one_iff H N)

example : search 4 1 3 = true := by decide +kernel
example : search 4 1 4 = true := by decide +kernel
example : search 3 1 3 = false := by decide +kernel
example : search 4 1 5 = false := by decide +kernel

-- Ordered counts: the zero summand counts as `0 + 3` and `3 + 0`; a diagonal pair counts once.
example : sumRep (({0, 3} : Finset ℕ) : Set ℕ) 3 = 2 := by rw [← cnt_eq_sumRep]; decide
example : sumRep (({2} : Finset ℕ) : Set ℕ) 4 = 1 := by rw [← cnt_eq_sumRep]; decide
example : sumRep (({0} : Finset ℕ) : Set ℕ) 0 = 1 := by rw [← cnt_eq_sumRep]; decide
example : sumRep (({1, 2, 3} : Finset ℕ) : Set ℕ) 4 = 3 := by rw [← cnt_eq_sumRep]; decide

-- Feasible at each predecessor, infeasible at each cutoff.
example : ∃ S ⊆ Finset.range 6, ∀ n, 0 ≤ n → n ≤ 5 →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 2 := feasible_zero_two_five
example : ¬ ∃ S ⊆ Finset.range 7, ∀ n, 0 ≤ n → n ≤ 6 →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 2 := not_feasible_zero_two_six
example : ∃ S ⊆ Finset.range 13, ∀ n, 0 ≤ n → n ≤ 12 →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 3 := feasible_zero_three_twelve
example : ¬ ∃ S ⊆ Finset.range 14, ∀ n, 0 ≤ n → n ≤ 13 →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 3 := not_feasible_zero_three_thirteen
example : ∃ S ⊆ Finset.range 15, ∀ n, 2 ≤ n → n ≤ 14 →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 3 := feasible_two_three_fourteen
example : ¬ ∃ S ⊆ Finset.range 16, ∀ n, 2 ≤ n → n ≤ 15 →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 3 := not_feasible_two_three_fifteen
example : ∃ S ⊆ Finset.range 56, ∀ n, 0 ≤ n → n ≤ 55 →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 4 := feasible_zero_four_fiftyfive
example : ¬ ∃ S ⊆ Finset.range 57, ∀ n, 0 ≤ n → n ≤ 56 →
    1 ≤ sumRep (S : Set ℕ) n ∧ sumRep (S : Set ℕ) n ≤ 4 := not_feasible_zero_four_fiftysix

-- The predecessor witnesses named in the module docstrings, checked here directly.
example : ∀ n < 6, 1 ≤ cnt {0, 1, 3, 5} n ∧ cnt {0, 1, 3, 5} n ≤ 2 := by decide
example : ∀ n < 13, 1 ≤ cnt {0, 1, 2, 5, 8, 11} n ∧ cnt {0, 1, 2, 5, 8, 11} n ≤ 3 := by decide
example : ∀ n < 15, 2 ≤ n → 1 ≤ cnt {1, 2, 3, 6, 9, 12} n ∧ cnt {1, 2, 3, 6, 9, 12} n ≤ 3 := by
  decide
-- `{0, 1, 2, 4}` is not a witness at `(0, 2)`: `2 = 0 + 2 = 1 + 1 = 2 + 0`.
example : cnt {0, 1, 2, 4} 2 = 3 := by decide

-- The explicit predecessor witness at `(0, 4)`, checked here directly.
example : ({0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53} : Finset ℕ) ⊆ Finset.range 56 ∧
    ∀ n < 56, 1 ≤ cnt {0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53} n ∧
      cnt {0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53} n ≤ 4 := by
  decide +kernel
-- It fails at `56 = 11 + 45 = 16 + 40 = 24 + 32`, which has six ordered representations.
example : cnt {0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 53} 56 = 6 := by decide

-- The cutoffs are the first infeasible ends.
example (N : ℕ) : Feasible 0 2 N ↔ N < 6 := feasible_zero_two_iff N
example (N : ℕ) : Feasible 0 3 N ↔ N < 13 := feasible_zero_three_iff N
example (N : ℕ) : Feasible 2 3 N ↔ N < 15 := feasible_two_three_iff N
example (N : ℕ) : Feasible 0 4 N ↔ N < 56 := feasible_zero_four_iff N

/--
info: 'ErdosSwarm.Erdos28Windows.search_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms search_iff

/--
info: 'ErdosSwarm.Erdos28Windows.feasible_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms feasible_one_iff

/--
info: 'ErdosSwarm.Erdos28Windows.feasible_zero_four_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms feasible_zero_four_iff

/--
info: 'ErdosSwarm.Erdos28Windows.feasible_two_three_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms feasible_two_three_iff

/--
info: 'ErdosSwarm.Erdos28Windows.feasible_zero_three_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms feasible_zero_three_iff

/--
info: 'ErdosSwarm.Erdos28Windows.feasible_zero_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms feasible_zero_two_iff
