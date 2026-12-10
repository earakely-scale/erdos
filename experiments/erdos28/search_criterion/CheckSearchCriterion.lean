import ErdosSwarm

/-! # The finite obstruction criterion for Erdős #28 through the verified Boolean search -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

-- The two window predicates agree, and the search decides both.
example (H B N : ℕ) : ErdosSwarm.Erdos28Windows.Feasible H B N ↔ FeasibleWindow H B N :=
  feasible_iff_feasibleWindow H B N

example (H B N : ℕ) : ErdosSwarm.Erdos28Windows.search H B N = true ↔ FeasibleWindow H B N :=
  search_iff_feasibleWindow H B N

example (H B N : ℕ) : ErdosSwarm.Erdos28Windows.search H B N = false ↔ ¬ FeasibleWindow H B N :=
  search_eq_false_iff H B N

-- The exact upstream statement, through the search.
example : (type_of% @_root_.Erdos28.erdos_28) ↔
    ∀ H B : ℕ, ∃ N ≥ H, ErdosSwarm.Erdos28Windows.search H B N = false :=
  erdos_28_iff_search

-- The same, with the upstream statement spelled out.
example :
    (∀ A : Set ℕ, (A + A)ᶜ.Finite →
      limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤) ↔
    ∀ H B : ℕ, ∃ N ≥ H, ErdosSwarm.Erdos28Windows.search H B N = false :=
  erdos_28_iff_search

-- The fixed-cap version with the strict `ℕ∞` limsup.
example (B : ℕ) : (∀ H, ∃ N ≥ H, ErdosSwarm.Erdos28Windows.search H B N = false) ↔
    ∀ A : Set ℕ, (A + A)ᶜ.Finite → (B : ℕ∞) < limsup (fun n => (sumRep A n : ℕ∞)) atTop :=
  search_obstructions_iff_lt_limsup B

-- An empty window `[10, 5]`: feasible even with cap `0`, the search returns `true`, and the
-- decidability instance agrees.
example : ErdosSwarm.Erdos28Windows.search 10 0 5 = true := by decide +kernel
example : FeasibleWindow 10 0 5 := (search_iff_feasibleWindow 10 0 5).mp (by decide +kernel)
example : FeasibleWindow 10 0 5 := by decide +kernel
-- A nonempty window `[3, 3]` with cap `0` is infeasible.
example : ¬ FeasibleWindow 3 0 3 := (search_eq_false_iff 3 0 3).mp (by decide +kernel)

-- The known cutoff at `H = 0`, `B = 4`: feasible up to `55`, infeasible from `56`.
example (N : ℕ) : FeasibleWindow 0 4 N ↔ N < 56 := feasibleWindow_zero_four_iff N
example : FeasibleWindow 0 4 55 := (feasibleWindow_zero_four_iff 55).mpr (by norm_num)
example : ¬ FeasibleWindow 0 4 56 := fun h => absurd ((feasibleWindow_zero_four_iff 56).mp h) (by norm_num)
example : ErdosSwarm.Erdos28Windows.search 0 4 55 = true :=
  (search_iff_feasibleWindow 0 4 55).mpr ((feasibleWindow_zero_four_iff 55).mpr (by norm_num))
example : ErdosSwarm.Erdos28Windows.search 0 4 56 = false :=
  (search_eq_false_iff 0 4 56).mpr fun h => absurd ((feasibleWindow_zero_four_iff 56).mp h) (by norm_num)
-- The window `[0, 56]` is a cap-four obstruction above the start `0`.
example : ∃ N ≥ 0, ErdosSwarm.Erdos28Windows.search 0 4 N = false :=
  ⟨56, Nat.zero_le _, by decide +kernel⟩

/-- info: 'ErdosSwarm.Erdos28.feasible_iff_feasibleWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.feasible_iff_feasibleWindow

/-- info: 'ErdosSwarm.Erdos28.search_eq_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.search_eq_false_iff

/-- info: 'ErdosSwarm.Erdos28.erdos_28_iff_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.erdos_28_iff_search

/-- info: 'ErdosSwarm.Erdos28.search_obstructions_iff_lt_limsup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.search_obstructions_iff_lt_limsup

/-- info: 'ErdosSwarm.Erdos28.feasibleWindow_zero_four_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.feasibleWindow_zero_four_iff
