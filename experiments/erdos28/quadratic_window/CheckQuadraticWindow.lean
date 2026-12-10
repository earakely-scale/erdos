import ErdosSwarm

/-! # Finite cap-three obstructions for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 ErdosSwarm.Erdos28Windows Finset
open scoped Classical

example (A : Set ℕ) (H : ℕ) :
    let L := 4 * H + 100
    (∀ n ∈ Icc H (2 * L ^ 2), sumRep A n ≤ 3) →
      L ^ 2 ≤ 32 * ((Icc H (L ^ 2)).filter fun n => sumRep A n = 0).card := by
  intro L hcap
  exact sq_le_thirtytwo_mul_missing_of_cap_three A (L := L) le_rfl hcap

example (A : Set ℕ) {H L : ℕ} (hL : 4 * H + 100 ≤ L)
    (h : ∀ n ∈ Icc H (2 * L ^ 2), sumRep A n ≤ 3) :
    L ^ 2 ≤ 32 * ((Icc H (L ^ 2)).filter fun n => sumRep A n = 0).card :=
  sq_le_thirtytwo_mul_missing_of_cap_three A hL h

example (H : ℕ) : ¬ Feasible H 3 (2 * (4 * H + 100) ^ 2) :=
  not_feasible_three_quadratic H

example (H : ℕ) : search H 3 (2 * (4 * H + 100) ^ 2) = false :=
  search_three_quadratic H

example (A : Set ℕ) (h : ∀ n ∈ Icc 0 20000, sumRep A n ≤ 3) :
    10000 ≤ 32 * ((Icc 0 10000).filter fun n => sumRep A n = 0).card :=
  sq_le_thirtytwo_mul_missing_of_cap_three A (H := 0) (L := 100) le_rfl h

example (A : Set ℕ) (h : ∀ n ∈ Icc 2 23328, sumRep A n ≤ 3) :
    11664 ≤ 32 * ((Icc 2 11664).filter fun n => sumRep A n = 0).card :=
  sq_le_thirtytwo_mul_missing_of_cap_three A (H := 2) (L := 108) le_rfl h

example : ¬ Feasible 0 3 20000 ∧ search 0 3 20000 = false :=
  ⟨not_feasible_three_quadratic 0, search_three_quadratic 0⟩

example : ¬ Feasible 2 3 23328 ∧ search 2 3 23328 = false :=
  ⟨not_feasible_three_quadratic 2, search_three_quadratic 2⟩

-- The certified first failures give the same two finite obstructions.
example : ¬ Feasible 0 3 20000 :=
  fun h => not_feasible_zero_three_thirteen (h.of_le (by decide))

example : ¬ Feasible 2 3 23328 :=
  fun h => not_feasible_two_three_fifteen (h.of_le (by decide))

/-- info: 'ErdosSwarm.Erdos28.sq_le_thirtytwo_mul_missing_of_cap_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.sq_le_thirtytwo_mul_missing_of_cap_three

/-- info: 'ErdosSwarm.Erdos28.not_feasible_three_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.not_feasible_three_quadratic

/-- info: 'ErdosSwarm.Erdos28.search_three_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28.search_three_quadratic
