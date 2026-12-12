import ErdosSwarm

/-! Check the #148 finiteness and monotonicity results against FC's literal solution set. -/

open ErdosSwarm.Erdos148

example (k : ℕ) :
    {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.Finite :=
  solutionSet_finite k

example (k : ℕ) (hk : 2 ≤ k) :
    {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard ≤
      {S : Finset ℕ | S.card = k + 1 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard :=
  F_le_F_succ k hk

example (k : ℕ) (hk : 3 ≤ k) :
    0 < {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard :=
  F_pos k hk

example : MonotoneOn Erdos148.F (Set.Ici 2) := F_monotoneOn

/-- The hypothesis `2 ≤ k` is needed: `F 1 = 1 > 0 = F 2` (`{1}` cannot be split). -/
example : Erdos148.F 2 < Erdos148.F 1 := by
  rw [Erdos148.F_one, Erdos148.F_two]; decide

/-- The split map on `{2, 3, 6}` and on the Sylvester set `{2, 3, 7, 43, 1806}`. -/
example : splitMax {2, 3, 6} = {2, 3, 7, 42} := by decide
example : splitMax {2, 3, 7, 43, 1806} = {2, 3, 7, 43, 1807, 3263442} := by decide +kernel

/-- Consistent with the exact values `F 3 = 1`, `F 4 = 6`, `F 5 = 72`, `F 6 = 2320`. -/
example : Erdos148.F 3 ≤ Erdos148.F 4 ∧ Erdos148.F 4 ≤ Erdos148.F 5 ∧
    Erdos148.F 5 ≤ Erdos148.F 6 := by
  rw [Erdos148.F_three, F_four, F_five, F_six]; decide

/-- info: 'ErdosSwarm.Erdos148.solutionSet_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solutionSet_finite

/-- info: 'ErdosSwarm.Erdos148.F_le_F_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_le_F_succ

/-- info: 'ErdosSwarm.Erdos148.F_monotoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_monotoneOn

/-- info: 'ErdosSwarm.Erdos148.F_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms F_pos
