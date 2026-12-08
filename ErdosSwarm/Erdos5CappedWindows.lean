import ErdosSwarm.Erdos5WindowGapCount

/-!
# Capped prime counts and spacings between indexed primes

Summing `min k (primesInWindow x H)` over starts in `[p_M, p_N)` counts each
window once for every occupancy level it reaches, up to `k`. The single-level
formula `primeWindowStartCount_eq_sum` telescopes over these levels. Only the first `k` spacings
at the two endpoints contribute a correction. Taking a unit difference in `H`
recovers the number of spacings `p_(n+k) - p_n` strictly greater than `H`.
-/

open Finset

namespace ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

/-- Distance from the prime of index `n` to the prime `k` indices later. -/
noncomputable def primeSpacing (n k : ℕ) : ℕ := nthPrime (n + k) - nthPrime n

/-- Total number of primes in the windows `(x, x+H]` for `p_M ≤ x < p_N`,
counting at most `k` primes per window. -/
noncomputable def cappedPrimeWindowCount (M N H k : ℕ) : ℕ :=
  ∑ x ∈ Ico (nthPrime M) (nthPrime N), min k (primesInWindow x H)

private theorem primeSpacing_succ (n k : ℕ) :
    primeSpacing n (k + 1) = primeGap n + primeSpacing (n + 1) k := by
  have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime
  have hfirst : nthPrime n ≤ nthPrime (n + 1) := hmono (Nat.le_succ n)
  have hlast : nthPrime (n + 1) ≤ nthPrime (n + 1 + k) := hmono (Nat.le_add_right _ _)
  simp only [primeSpacing, primeGap, show n + (k + 1) = n + 1 + k by omega]
  omega

private theorem cappedPrimeWindowCount_succ_cap (M N H k : ℕ) :
    cappedPrimeWindowCount M N H (k + 1) =
      cappedPrimeWindowCount M N H k + primeWindowStartCount M N H (k + 1) := by
  unfold cappedPrimeWindowCount primeWindowStartCount
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> omega

/-- The exact endpoint correction relating capped windows to truncated spacings. -/
theorem cappedPrimeWindowCount_add_endpoints {M N : ℕ} (hMN : M ≤ N) (H k : ℕ) :
    cappedPrimeWindowCount M N H k + (∑ j ∈ range k, (H - primeSpacing M j)) =
      (∑ n ∈ Ico M N, min H (primeSpacing n k)) + ∑ j ∈ range k, (H - primeSpacing N j) := by
  induction k with
  | zero => simp [cappedPrimeWindowCount, primeSpacing]
  | succ k ih =>
    let f (n : ℕ) := min H (primeSpacing n k)
    -- The contribution of level `k+1` is the extra length in the longer truncated spacing.
    have hlevel : primeWindowStartCount M N H (k + 1) + (∑ n ∈ Ico M N, f (n + 1)) =
        ∑ n ∈ Ico M N, min H (primeSpacing n (k + 1)) := by
      rw [primeWindowStartCount_eq_sum hMN, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      change min (primeGap n) (H - primeSpacing (n + 1) k) + min H (primeSpacing (n + 1) k) = _
      rw [primeSpacing_succ]
      omega
    have hshift : f M + (∑ n ∈ Ico M N, f (n + 1)) = (∑ n ∈ Ico M N, f n) + f N := by
      rw [sum_Ico_add' f, ← sum_eq_sum_Ico_succ_bot (show M < N + 1 by omega),
        sum_Ico_succ_top hMN]
    have hend (n : ℕ) : f n + (H - primeSpacing n k) = H := by
      dsimp [f]
      omega
    rw [cappedPrimeWindowCount_succ_cap, sum_range_succ, sum_range_succ]
    change cappedPrimeWindowCount M N H k + _ = (∑ n ∈ Ico M N, f n) + _ at ih
    have hM := hend M
    have hN := hend N
    omega

/-- The unit increment in the window length gives the strict spacing tail,
with a counting correction at each endpoint. -/
theorem cappedPrimeWindowCount_increment_add_endpoints {M N : ℕ} (hMN : M ≤ N) (H k : ℕ) :
    cappedPrimeWindowCount M N (H + 1) k - cappedPrimeWindowCount M N H k +
        ((range k).filter fun j => primeSpacing M j ≤ H).card =
      ((Ico M N).filter fun n => H < primeSpacing n k).card +
        ((range k).filter fun j => primeSpacing N j ≤ H).card := by
  have hmono : cappedPrimeWindowCount M N H k ≤ cappedPrimeWindowCount M N (H + 1) k := by
    refine sum_le_sum fun x _ => min_le_min_left k ?_
    rw [primesInWindow_eq_sub, primesInWindow_eq_sub]
    exact Nat.sub_le_sub_right (Nat.monotone_primeCounting (by omega)) _
  have endpoint (n : ℕ) : (∑ j ∈ range k, (H + 1 - primeSpacing n j)) =
      (∑ j ∈ range k, (H - primeSpacing n j)) +
        ((range k).filter fun j => primeSpacing n j ≤ H).card := by
    rw [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  have interior : (∑ n ∈ Ico M N, min (H + 1) (primeSpacing n k)) =
      (∑ n ∈ Ico M N, min H (primeSpacing n k)) +
        ((Ico M N).filter fun n => H < primeSpacing n k).card := by
    rw [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs <;> omega
  have h := cappedPrimeWindowCount_add_endpoints hMN H k
  have hs := cappedPrimeWindowCount_add_endpoints hMN (H + 1) k
  rw [endpoint, endpoint, interior] at hs
  omega

/-- Omitting the endpoint correction costs at most `(k-1)H`, uniformly in
both prime indices. -/
theorem cappedPrimeWindowCount_dist_le {M N : ℕ} (hMN : M ≤ N) (H k : ℕ) :
    Nat.dist (cappedPrimeWindowCount M N H k) (∑ n ∈ Ico M N, min H (primeSpacing n k)) ≤
      (k - 1) * H := by
  cases k with
  | zero => simp [cappedPrimeWindowCount, primeSpacing]
  | succ k =>
    have endpoint (n : ℕ) : (∑ j ∈ range (k + 1), (H - primeSpacing n j)) =
        (∑ j ∈ range k, (H - primeSpacing n (j + 1))) + H := by
      rw [sum_range_succ']
      simp [primeSpacing]
    have bound (n : ℕ) : (∑ j ∈ range k, (H - primeSpacing n (j + 1))) ≤ k * H :=
      calc _ ≤ ∑ _j ∈ range k, H := sum_le_sum fun _ _ => Nat.sub_le _ _
           _ = _ := by simp
    have h := cappedPrimeWindowCount_add_endpoints hMN H (k + 1)
    rw [endpoint, endpoint] at h
    have hM := bound M
    have hN := bound N
    simp only [Nat.add_sub_cancel, Nat.dist]
    omega

/-- Omitting the endpoint correction in the increment costs at most `k-1`
spacings at any length. -/
theorem cappedPrimeWindowCount_increment_dist_le {M N : ℕ} (hMN : M ≤ N) (H k : ℕ) :
    Nat.dist (cappedPrimeWindowCount M N (H + 1) k - cappedPrimeWindowCount M N H k)
      ((Ico M N).filter fun n => H < primeSpacing n k).card ≤ k - 1 := by
  cases k with
  | zero => simp [cappedPrimeWindowCount, primeSpacing]
  | succ k =>
    have endpoint (n : ℕ) :
        1 ≤ ((range (k + 1)).filter fun j => primeSpacing n j ≤ H).card ∧
        ((range (k + 1)).filter fun j => primeSpacing n j ≤ H).card ≤ k + 1 := by
      constructor
      · apply card_pos.mpr
        exact ⟨0, by simp [primeSpacing]⟩
      · simpa only [card_range] using card_filter_le (range (k + 1)) (fun j => primeSpacing n j ≤ H)
    have h := cappedPrimeWindowCount_increment_add_endpoints hMN H (k + 1)
    have hM := endpoint M
    have hN := endpoint N
    simp only [Nat.dist]
    omega

end ErdosSwarm.Erdos5
