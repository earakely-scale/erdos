import ErdosSwarm

/-! Check the two low digits, the translated and empty intervals, and the proof axioms. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

local notation "R" => sumRep (digitFamily 5 {0, 1, 3})

example (m : ℕ) : R (5 * m + 3) = 2 * R m ∧ R (5 * m + 4) = 2 * R m :=
  sumRep_baseFive_three_four_eq_two_mul m

example (H N : ℕ) : N / 5 ≤ ((Ico H (H + N)).filter fun n => R n = R (n + 1)).card :=
  div_five_le_card_sumRep_baseFive_eq_succ H N

example : 1 ≤ ((Ico 4 9).filter fun n => R n = R (n + 1)).card :=
  div_five_le_card_sumRep_baseFive_eq_succ 4 5

-- The last start in [4, 9) is counted even though its successor lies outside the interval.
example : 8 ∈ (Ico 4 9).filter (fun n => R n = R (n + 1)) := by
  obtain ⟨h₃, h₄⟩ := sumRep_baseFive_three_four_eq_two_mul 1
  exact mem_filter.mpr ⟨by decide, h₃.trans h₄.symm⟩

example (H : ℕ) : ((Ico H (H + 0)).filter fun n => R n = R (n + 1)).card = 0 := by
  simp

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_three_four_eq_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_three_four_eq_two_mul

/-- info: 'ErdosSwarm.Erdos28Windows.div_five_le_card_sumRep_baseFive_eq_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms div_five_le_card_sumRep_baseFive_eq_succ
