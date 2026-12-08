import ErdosSwarm

/-! Check the consecutive-gap formulas and their half-open endpoints through the root import. -/

open Finset ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

example {M N : ℕ} (hMN : M ≤ N) (H j : ℕ) :
    ((Ico (nthPrime M) (nthPrime N)).filter fun x => j + 1 ≤ primesInWindow x H).card =
      ∑ n ∈ Ico M N,
        min (primeGap n) (H - (nthPrime (n + 1 + j) - nthPrime (n + 1))) :=
  primeWindowStartCount_eq_sum hMN H j

example {M N : ℕ} (hMN : M ≤ N) (H j : ℕ) :
    ((Ico (nthPrime M) (nthPrime N)).filter fun x => j + 1 ≤ primesInWindow x (H + 1)).card =
      ((Ico (nthPrime M) (nthPrime N)).filter fun x => j + 1 ≤ primesInWindow x H).card +
        ((Ico M N).filter fun n =>
          nthPrime (n + 1 + j) - nthPrime (n + 1) ≤ H ∧
          H < nthPrime (n + 1 + j) - nthPrime (n + 1) + primeGap n).card :=
  primeWindowStartCount_succ hMN H j

example {M N : ℕ} (hMN : M ≤ N) (H : ℕ) :
    primeWindowStartCount M N (H + 1) 1 - primeWindowStartCount M N H 1 =
      ((Ico M N).filter fun n => H < primeGap n).card := by
  rw [primeWindowStartCount_one_succ hMN, Nat.add_sub_cancel_left]

example (M N j : ℕ) : primeWindowStartCount M N 0 (j + 1) = 0 := by
  simp [primeWindowStartCount, primesInWindow]

example (M H k : ℕ) : primeWindowStartCount M M H k = 0 := by
  simp [primeWindowStartCount]

-- The starts in [5,7) are 5 and 6. Only (6,11] contains both 7 and 11.
example : primeWindowStartCount 2 3 4 2 = 0 ∧ primeWindowStartCount 2 3 5 2 = 1 := by
  simp only [primeWindowStartCount, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
  decide

-- On [3,11), only the gap from 7 to 11 is strictly longer than two.
example : primeWindowStartCount 1 4 2 1 = 6 ∧ primeWindowStartCount 1 4 3 1 = 7 := by
  simp only [primeWindowStartCount, Nat.nth_prime_one_eq_three, Nat.nth_prime_four_eq_eleven]
  decide

#print axioms ErdosSwarm.Erdos5.primeWindowStartCount_eq_sum
#print axioms ErdosSwarm.Erdos5.primeWindowStartCount_one_eq_sum
#print axioms ErdosSwarm.Erdos5.primeWindowStartCount_succ
#print axioms ErdosSwarm.Erdos5.primeWindowStartCount_one_succ
