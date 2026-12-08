import ErdosSwarm.Erdos5PrefixMeanFrequency

/-!
# Counting the starts of prime-free intervals

In the gap from `pₙ` to `pₙ₊₁`, an integer `x` starts a prime-free interval
`(x, x + H]` exactly when `pₙ ≤ x < pₙ₊₁ - H`. Counting these starts gives
a finite identity summed over consecutive prime gaps.

For the variable length `c log x`, the integer horizon `⌊c log pₙ₊₁⌋` suffices
throughout that gap. The resulting count bounds the sum of the positive parts
of `primeGap n - c log pₙ₊₁` with no loss at the endpoints.
-/

open Finset Real
open scoped Classical

namespace ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

/-- Integers `x` for which the interval `(x, x + c log x]` contains no prime. -/
def primeFreeStarts (c : ℝ) : Set ℕ :=
  {x | ∀ q : ℕ, q.Prime → x < q → (x : ℝ) + c * log x < q}

/-- Counting a predicate on a prime-indexed interval splits over its consecutive gaps. -/
private theorem card_filter_prime_intervals (P : ℕ → Prop) {M N : ℕ} (hMN : M ≤ N) :
    ((Ico (nthPrime M) (nthPrime N)).filter P).card =
      ∑ n ∈ Ico M N, ((Ico (nthPrime n) (nthPrime (n + 1))).filter P).card := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime
    rw [← Ico_union_Ico_eq_Ico (hmono hn) (hmono (Nat.le_succ n)), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      ih, sum_Ico_succ_top hn]

private theorem card_fixed_prime_gap (n H : ℕ) :
    ((Ico (nthPrime n) (nthPrime (n + 1))).filter
      (fun x => ∀ q : ℕ, q.Prime → x < q → x + H < q)).card = primeGap n - H := by
  have hset : (Ico (nthPrime n) (nthPrime (n + 1))).filter
      (fun x => ∀ q : ℕ, q.Prime → x < q → x + H < q) =
      Ico (nthPrime n) (nthPrime (n + 1) - H) := by
    ext x
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, h⟩
      have := h _ (Nat.prime_nth_prime (n + 1)) hhi
      exact ⟨hlo, by omega⟩
    · rintro ⟨hlo, h⟩
      have hend : x + H < nthPrime (n + 1) := by omega
      refine ⟨⟨hlo, by omega⟩, fun q hq hxq => hend.trans_le ?_⟩
      -- At least n + 1 primes are at most x, hence are strictly below q.
      have hindex : n + 1 ≤ Nat.count Nat.Prime q :=
        (lt_primeCounting_of_nth_prime_le hlo).trans_le (Nat.count_monotone Nat.Prime hxq)
      exact (Nat.nth_monotone Nat.infinite_setOfPred_prime hindex).trans_eq (Nat.nth_count hq)
  rw [hset, Nat.card_Ico, primeGap]
  omega

/-- For an integer length `H`, each gap contributes its length minus `H`, truncated at zero. -/
theorem card_primeFreeStarts_fixed {M N : ℕ} (hMN : M ≤ N) (H : ℕ) :
    ((Ico (nthPrime M) (nthPrime N)).filter
      (fun x => ∀ q : ℕ, q.Prime → x < q → x + H < q)).card =
      ∑ n ∈ Ico M N, (primeGap n - H) := by
  rw [card_filter_prime_intervals _ hMN]
  exact sum_congr rfl fun n _ => card_fixed_prime_gap n H

private theorem excess_le_card_primeFreeStarts (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    max ((primeGap n : ℝ) - c * log (nthPrime (n + 1))) 0 ≤
      (((Ico (nthPrime n) (nthPrime (n + 1))).filter (· ∈ primeFreeStarts c)).card : ℝ) := by
  let H := ⌊c * log (nthPrime (n + 1))⌋₊
  have hfloor : (H : ℝ) ≤ c * log (nthPrime (n + 1)) :=
    Nat.floor_le (mul_nonneg hc (log_natCast_nonneg _))
  refine le_trans (b := ((primeGap n - H : ℕ) : ℝ)) ?_ ?_
  · apply max_le _ (Nat.cast_nonneg _)
    have h : primeGap n ≤ (primeGap n - H) + H := by omega
    have hr : (primeGap n : ℝ) ≤ ((primeGap n - H : ℕ) : ℝ) + H := by exact_mod_cast h
    linarith
  · rw [← card_fixed_prime_gap n H]
    apply Nat.cast_le.mpr
    apply card_le_card
    refine monotone_filter_right _ fun x hx hfixed q hq hxq => ?_
    have hpos : 0 < (x : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime n).pos.trans_le (mem_Ico.mp hx).1
    have hlog := log_le_log hpos (Nat.cast_le.mpr (mem_Ico.mp hx).2.le)
    have hlt : c * log (nthPrime (n + 1)) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hstep : (x : ℝ) + H + 1 ≤ q := by exact_mod_cast (Nat.succ_le_of_lt (hfixed q hq hxq))
    linarith [mul_le_mul_of_nonneg_left hlog hc]

/-- The sum of the positive gap excesses over `c log pₙ₊₁` is a lower bound on the number
of starts of prime-free intervals of length `c log x` in the same block. -/
theorem sum_gap_excess_le_card_primeFreeStarts {M N : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∑ n ∈ Ico M N, max ((primeGap n : ℝ) - c * log (nthPrime (n + 1))) 0 ≤
      (((Ico (nthPrime M) (nthPrime N)).filter (· ∈ primeFreeStarts c)).card : ℝ) := by
  rcases le_total M N with hMN | hNM
  · rw [card_filter_prime_intervals _ hMN, Nat.cast_sum]
    exact sum_le_sum fun n _ => excess_le_card_primeFreeStarts n hc
  · rw [Ico_eq_empty_of_le hNM, sum_empty]
    exact Nat.cast_nonneg _

end ErdosSwarm.Erdos5
