import ErdosSwarm

/-!
# Checks for the range of the base-five representation function
-/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example (m : ℕ) :
    (∃ n, sumRep (digitFamily 5 {0, 1, 3}) n = m) ↔ 0 < m ∧ m % 4 ≠ 3 :=
  exists_sumRep_baseFive_eq_iff m

example (m : ℕ) :
    (∀ N : ℕ, ∃ n ≥ N, sumRep (digitFamily 5 {0, 1, 3}) n = m) ↔
      0 < m ∧ m % 4 ≠ 3 :=
  unbounded_sumRep_baseFive_eq_iff m

example (k t : ℕ) :
    ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ 4 * t + 3).card =
      ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ 4 * t + 2).card :=
  baseFiveSmallCount_four_mul_add_three k t

-- These attained counts each have witnesses above every prescribed lower bound.
example (N : ℕ) (m : ℕ) (hm : m ∈ ({1, 2, 5} : Finset ℕ)) :
    ∃ n ≥ N, sumRep (digitFamily 5 {0, 1, 3}) n = m := by
  apply (unbounded_sumRep_baseFive_eq_iff m).2 _ N
  fin_cases hm <;> decide

example (n m : ℕ) (hm : m ∈ ({0, 3, 7} : Finset ℕ)) :
    sumRep (digitFamily 5 {0, 1, 3}) n ≠ m := by
  intro heq
  have h := (exists_sumRep_baseFive_eq_iff m).1 ⟨n, heq⟩
  fin_cases hm <;> simp at h

example (k : ℕ) : baseFiveSmallCount k 7 = baseFiveSmallCount k 6 :=
  baseFiveSmallCount_four_mul_add_three k 1

-- Independent ordered-pair counts in the three-digit block.
example : [0, 1, 2, 11, 16, 61, 86].map (cnt (digitBlock 5 {0, 1, 3} 3)) =
    [1, 2, 1, 4, 5, 6, 9] := by decide

/-- info: 'ErdosSwarm.Erdos28Windows.exists_sumRep_baseFive_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sumRep_baseFive_eq_iff

/-- info: 'ErdosSwarm.Erdos28Windows.unbounded_sumRep_baseFive_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_sumRep_baseFive_eq_iff

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSmallCount_four_mul_add_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms baseFiveSmallCount_four_mul_add_three
