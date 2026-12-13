import ErdosSwarm.Erdos28BaseFiveReset

/-!
# Equal adjacent representation counts for the base-five digit family

Both low digits `3` and `4` double the ordered representation count of the
high part. Thus each starting position congruent to `3` modulo `5` has the
same count as its successor.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset
open ErdosSwarm.Erdos28BaseFiveIntervals (sumRep_baseFive_eq_foldl)

local notation "R" => sumRep (digitFamily 5 {0, 1, 3})

/-- Appending a low digit of three or four doubles the number of ordered representations. -/
theorem sumRep_baseFive_three_four_eq_two_mul (m : ℕ) :
    R (5 * m + 3) = 2 * R m ∧ R (5 * m + 4) = 2 * R m := by
  have reset {r : ℕ} (hr : r ∈ ({3, 4} : Finset ℕ)) (h : R r = 2) :
      R (5 * m + r) = 2 * R m := by
    simpa only [pow_zero, one_mul, zero_add, pow_one, Nat.add_comm r (5 * m), h] using
      sumRep_baseFive_mul_of_reset (k := 0) (n := 0) (by decide) hr m
  have low : R 3 = 2 ∧ R 4 = 2 := by
    rw [sumRep_baseFive_eq_foldl 3, sumRep_baseFive_eq_foldl 4]
    decide
  exact ⟨reset (by decide) low.1, reset (by decide) low.2⟩

/-- Any interval of length `N` contains at least `N / 5` starts of equal adjacent counts. -/
theorem div_five_le_card_sumRep_baseFive_eq_succ (H N : ℕ) :
    N / 5 ≤ ((Ico H (H + N)).filter fun n => R n = R (n + 1)).card := by
  rw [← card_range (N / 5)]
  -- Start at the first number at least H congruent to 3 modulo 5, then advance by fives.
  refine card_le_card_of_injOn (fun i => 5 * ((H + 1) / 5 + i) + 3) ?_ ?_
  · intro i hi
    have hi' := mem_range.mp hi
    dsimp only
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    obtain ⟨h₃, h₄⟩ := sumRep_baseFive_three_four_eq_two_mul ((H + 1) / 5 + i)
    exact h₃.trans h₄.symm
  · intro i _ j _ hij
    dsimp at hij
    omega

end ErdosSwarm.Erdos28Windows
