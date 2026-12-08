import ErdosSwarm.Erdos5PrimeFreeStarts
import ErdosSwarm.Erdos5WindowMoments

/-!
# Counting prime windows by consecutive gaps

For a start in `[pₙ, pₙ₊₁)`, the first prime to its right is `pₙ₊₁`. To see
`j+1` primes the window must reach `pₙ₊₁₊ⱼ`. Once the length covers the span
from the first to the last of these primes, each additional unit of length
admits one more start until the entire gap has been counted.
-/

open Finset

namespace ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

/-- Distance from the first to the last of the next `j+1` primes after `pₙ`. -/
noncomputable def followingPrimeSpan (n j : ℕ) : ℕ :=
  nthPrime (n + 1 + j) - nthPrime (n + 1)

/-- Number of starts in `[p_M, p_N)` with at least `k` primes in `(x, x+H]`. -/
noncomputable def primeWindowStartCount (M N H k : ℕ) : ℕ :=
  ((Ico (nthPrime M) (nthPrime N)).filter fun x => k ≤ primesInWindow x H).card

private theorem nth_prime_le_iff {i y : ℕ} :
    nthPrime i ≤ y ↔ i < y.primeCounting :=
  ⟨lt_primeCounting_of_nth_prime_le, fun h => Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count h)⟩

/-- Within a single gap the last required prime determines the lower endpoint
of the interval of allowed starts. -/
private theorem card_starts_in_gap (n H j : ℕ) :
    primeWindowStartCount n (n + 1) H (j + 1) =
      min (primeGap n) (H - followingPrimeSpan n j) := by
  have hset : ((Ico (nthPrime n) (nthPrime (n + 1))).filter
      fun x => j + 1 ≤ primesInWindow x H) =
      Ico (max (nthPrime n) (nthPrime (n + 1 + j) - H)) (nthPrime (n + 1)) := by
    ext x
    simp only [mem_filter, mem_Ico, max_le_iff]
    by_cases hx : nthPrime n ≤ x ∧ x < nthPrime (n + 1)
    · have hlow := nth_prime_le_iff.mp hx.1
      have hhigh : x.primeCounting ≤ n + 1 :=
        le_of_not_gt fun h => hx.2.not_ge (nth_prime_le_iff.mpr h)
      have hcount : x.primeCounting = n + 1 := by omega
      have hend := nth_prime_le_iff (i := n + 1 + j) (y := x + H)
      rw [primesInWindow_eq_sub, hcount]
      omega
    · omega
  rw [primeWindowStartCount, hset, Nat.card_Ico, followingPrimeSpan, primeGap]
  have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime
  have hfirst : nthPrime n ≤ nthPrime (n + 1) := hmono (Nat.le_succ n)
  have hlast : nthPrime (n + 1) ≤ nthPrime (n + 1 + j) := hmono (Nat.le_add_right _ _)
  omega

/-- Count starts by summing, over the preceding gaps, the length left after
covering the next prime span, capped at the length of the gap itself. -/
theorem primeWindowStartCount_eq_sum {M N : ℕ} (hMN : M ≤ N) (H j : ℕ) :
    primeWindowStartCount M N H (j + 1) =
      ∑ n ∈ Ico M N, min (primeGap n) (H - followingPrimeSpan n j) := by
  induction N, hMN using Nat.le_induction with
  | base => simp [primeWindowStartCount]
  | succ N hMN ih =>
    have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime
    rw [sum_Ico_succ_top hMN, ← ih, ← card_starts_in_gap]
    unfold primeWindowStartCount
    simp only [card_filter]
    exact (sum_Ico_consecutive _ (hmono hMN) (hmono (Nat.le_succ N))).symm

/-- Each gap contributes its length truncated at `H` to the nonempty-window count. -/
theorem primeWindowStartCount_one_eq_sum {M N : ℕ} (hMN : M ≤ N) (H : ℕ) :
    primeWindowStartCount M N H 1 = ∑ n ∈ Ico M N, min (primeGap n) H := by
  simpa [followingPrimeSpan] using primeWindowStartCount_eq_sum hMN H 0

/-- Increasing the window length by one counts the gaps whose next required
prime span is covered and for which some starts are still missing. -/
theorem primeWindowStartCount_succ {M N : ℕ} (hMN : M ≤ N) (H j : ℕ) :
    primeWindowStartCount M N (H + 1) (j + 1) =
      primeWindowStartCount M N H (j + 1) +
        ((Ico M N).filter fun n =>
          followingPrimeSpan n j ≤ H ∧ H < followingPrimeSpan n j + primeGap n).card := by
  rw [primeWindowStartCount_eq_sum hMN, primeWindowStartCount_eq_sum hMN,
    card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> omega

/-- The first difference of the nonempty-window count is the exact number
of gaps strictly longer than the old length. -/
theorem primeWindowStartCount_one_succ {M N : ℕ} (hMN : M ≤ N) (H : ℕ) :
    primeWindowStartCount M N (H + 1) 1 = primeWindowStartCount M N H 1 +
      ((Ico M N).filter fun n => H < primeGap n).card := by
  simpa [followingPrimeSpan] using primeWindowStartCount_succ hMN H 0

end ErdosSwarm.Erdos5
