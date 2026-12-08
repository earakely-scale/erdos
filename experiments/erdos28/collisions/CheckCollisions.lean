import ErdosSwarm

/-! # Repeated differences and ordered representations for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset
open ErdosSwarm.Erdos530Gap (differenceStarts)

example (S : Finset ℕ) (s : ℕ) :
    strictSumCount S s = ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = s).card :=
  strictSumCount_eq_card_pairs S s

example (S : Finset ℕ) (s : ℕ) :
    sumRep (S : Set ℕ) s = 2 * strictSumCount S s + if ∃ a ∈ S, 2 * a = s then 1 else 0 :=
  sumRep_eq_twice_strictSumCount S s

example (S : Finset ℕ) (N : ℕ) (hS : S ⊆ range N) :
    (∑ h ∈ Ico 1 N, ((S.filter fun x => x + h ∈ S).card).choose 2) =
      2 * (∑ s ∈ range (2 * N), (strictSumCount S s).choose 2) +
        ∑ a ∈ S, strictSumCount S (2 * a) :=
  sum_choose_two_differenceStarts_eq hS

example (S : Finset ℕ) (N : ℕ) (hS : S ⊆ range N) :
    S.card.choose 2 ≤ N - 1 + 2 * (∑ s ∈ range (2 * N), (strictSumCount S s).choose 2) +
      ∑ a ∈ S, strictSumCount S (2 * a) :=
  choose_card_le_sum_collisions hS

example : (∑ h ∈ Ico 1 0, (differenceStarts ∅ h).card.choose 2) =
    2 * (∑ s ∈ range 0, (strictSumCount ∅ s).choose 2) +
      ∑ a ∈ (∅ : Finset ℕ), strictSumCount ∅ (2 * a) :=
  sum_choose_two_differenceStarts_eq (N := 0) (S := ∅) (empty_subset _)

example : sumRep ((∅ : Finset ℕ) : Set ℕ) 0 = 0 := by
  rw [sumRep_eq_twice_strictSumCount]
  decide

private def three : Finset ℕ := {0, 1, 2}
private def four : Finset ℕ := {0, 1, 2, 3}

-- The difference 1 repeats in {0,1,2}. Its cross sum is 2 = 0+2 = 1+1.
example : (∑ h ∈ Ico 1 3, (differenceStarts three h).card.choose 2) = 1 ∧
    (∑ s ∈ range 6, (strictSumCount three s).choose 2) = 0 ∧
    (∑ a ∈ three, strictSumCount three (2 * a)) = 1 := by decide

example : sumRep (three : Set ℕ) 2 = 3 := by
  rw [sumRep_eq_twice_strictSumCount]
  decide

-- In {0,1,2,3} the sum 3 has two off-diagonal representations, and 2 and 4 have diagonals.
example : (∑ h ∈ Ico 1 4, (differenceStarts four h).card.choose 2) = 4 ∧
    (∑ s ∈ range 8, (strictSumCount four s).choose 2) = 1 ∧
    (∑ a ∈ four, strictSumCount four (2 * a)) = 2 := by decide

example : sumRep (four : Set ℕ) 3 = 4 := by
  rw [sumRep_eq_twice_strictSumCount]
  decide

#print axioms sumRep_eq_twice_strictSumCount
#print axioms sum_choose_two_differenceStarts_eq
#print axioms choose_card_le_sum_collisions
