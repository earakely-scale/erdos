import ErdosSwarm

/-! Check the capped-window identities with the prime indices and half-open endpoints written out. -/

open Finset ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

example {M N : ℕ} (hMN : M ≤ N) (H k : ℕ) :
    (∑ x ∈ Ico (nthPrime M) (nthPrime N), min k (primesInWindow x H)) +
        (∑ j ∈ range k, (H - (nthPrime (M + j) - nthPrime M))) =
      (∑ n ∈ Ico M N, min H (nthPrime (n + k) - nthPrime n)) +
        ∑ j ∈ range k, (H - (nthPrime (N + j) - nthPrime N)) :=
  cappedPrimeWindowCount_add_endpoints hMN H k

example {M N : ℕ} (hMN : M ≤ N) (H k : ℕ) :
    (∑ x ∈ Ico (nthPrime M) (nthPrime N), min k (primesInWindow x (H + 1))) -
        (∑ x ∈ Ico (nthPrime M) (nthPrime N), min k (primesInWindow x H)) +
        ((range k).filter fun j => nthPrime (M + j) - nthPrime M ≤ H).card =
      ((Ico M N).filter fun n => H < nthPrime (n + k) - nthPrime n).card +
        ((range k).filter fun j => nthPrime (N + j) - nthPrime N ≤ H).card :=
  cappedPrimeWindowCount_increment_add_endpoints hMN H k

example (M N H : ℕ) : cappedPrimeWindowCount M N H 0 = 0 ∧
    ((Ico M N).filter fun n => H < primeSpacing n 0).card = 0 := by
  simp [cappedPrimeWindowCount, primeSpacing]

example (M H k : ℕ) : cappedPrimeWindowCount M M H k = 0 := by simp [cappedPrimeWindowCount]

example (M N k : ℕ) : cappedPrimeWindowCount M N 0 k = 0 := by
  simp [cappedPrimeWindowCount, primesInWindow]

-- At cap one the endpoint counts cancel exactly, recovering the strict ordinary gap tail.
example {M N : ℕ} (hMN : M ≤ N) (H : ℕ) :
    cappedPrimeWindowCount M N (H + 1) 1 - cappedPrimeWindowCount M N H 1 =
      ((Ico M N).filter fun n => H < primeGap n).card :=
  Nat.eq_of_dist_eq_zero (Nat.le_zero.mp (cappedPrimeWindowCount_increment_dist_le hMN H 1))

-- For the sole start x = 2, both (2,5] and (2,6] contain two primes. The
-- three-step spacing is 7 − 2 = 5, so its truncation and its tail both differ from the window counts.
example : cappedPrimeWindowCount 0 1 3 3 = 2 ∧
    (∑ n ∈ Ico 0 1, min 3 (primeSpacing n 3)) = 3 ∧
    cappedPrimeWindowCount 0 1 4 3 - cappedPrimeWindowCount 0 1 3 3 = 0 ∧
    ((Ico 0 1).filter fun n => 3 < primeSpacing n 3).card = 1 := by
  have hc : cappedPrimeWindowCount 0 1 3 3 = 2 ∧ cappedPrimeWindowCount 0 1 4 3 = 2 := by
    simp only [cappedPrimeWindowCount, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    decide
  simp [show Ico 0 1 = {0} by decide, hc.1, hc.2, primeSpacing]
  rw [card_filter, sum_singleton]
  norm_num

#print axioms ErdosSwarm.Erdos5.cappedPrimeWindowCount_add_endpoints
#print axioms ErdosSwarm.Erdos5.cappedPrimeWindowCount_increment_add_endpoints
#print axioms ErdosSwarm.Erdos5.cappedPrimeWindowCount_dist_le
#print axioms ErdosSwarm.Erdos5.cappedPrimeWindowCount_increment_dist_le
