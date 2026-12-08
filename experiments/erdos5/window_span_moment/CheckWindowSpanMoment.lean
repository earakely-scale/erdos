import ErdosSwarm

/-! Root-import checks for windows with at least `j+1` primes and the joint law of the
normalized gap and the normalized following span. -/

open Filter Finset MeasureTheory Real ErdosSwarm.Erdos5
open scoped Topology

-- `A_N` counts the starts `x ∈ [p₀, p_N)` whose window `(x, x + H]` has at least `j+1` primes.
example (N H j : ℕ) : primeWindowStartCount 0 N H (j + 1) =
    ((Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime N)).filter
      fun x => j + 1 ≤ ((Ioc x (x + H)).filter Nat.Prime).card).card := rfl

-- The normalized span is `(p_{n+1+j} - p_{n+1}) / log n`.
example (n j : ℕ) : normalizedSpan n j =
    ((Nat.nth Nat.Prime (n + 1 + j) - Nat.nth Nat.Prime (n + 1) : ℕ) : ℝ) / Real.log n := rfl

-- The explicit bound, with `A_N` unfolded.
example (N : ℕ) (hN : 2 ≤ N) (c : ℝ) (hc : 0 ≤ c) (j : ℕ) :
    |(((Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime N)).filter
          fun x => j + 1 ≤ primesInWindow x ⌊c * Real.log N⌋₊).card : ℝ) / (N * Real.log N) -
        (∑ n ∈ range N, min (Erdos5.normalizedGap n) (max (c - normalizedSpan n j) 0)) / N| ≤
      c / N + (1 + c) / Real.log N :=
  abs_primeWindowStartCount_sub_le hN hc j

-- The first limit, with `A_N` unfolded.
example (c : ℝ) (hc : 0 ≤ c) (j : ℕ) :
    Tendsto (fun N : ℕ =>
      (((Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime N)).filter
          fun x => j + 1 ≤ primesInWindow x ⌊c * Real.log N⌋₊).card : ℝ) / (N * Real.log N) -
        (∑ n ∈ range N, min (Erdos5.normalizedGap n) (max (c - normalizedSpan n j) 0)) / N)
      atTop (𝓝 0) :=
  tendsto_primeWindowStartCount_sub_gapSpanMean hc j

-- The second limit, with `A_N` unfolded at `N = φ i + 1`: the limit is `∫ min p₁₊ (c - p₂)₊ dμ`.
example (c : ℝ) (hc : 0 ≤ c) (j : ℕ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hμ : Tendsto (fun i => empiricalGapSpanLaw j (φ i)) atTop (𝓝 μ)) :
    Tendsto (fun i =>
      (((Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime (φ i + 1))).filter
          fun x => j + 1 ≤ primesInWindow x ⌊c * Real.log ((φ i + 1 : ℕ) : ℝ)⌋₊).card : ℝ) /
        (((φ i + 1 : ℕ) : ℝ) * Real.log ((φ i + 1 : ℕ) : ℝ))) atTop
      (𝓝 (∫ p, min (max p.1 0) (max (c - p.2) 0) ∂(μ : Measure (ℝ × ℝ)))) :=
  tendsto_primeWindowStartCount_of_tendsto_empiricalGapSpanLaw hc j hφ hμ

-- The same limit with the bounded test function `min p₁₊ (c - p₂₊)₊`.
example (c : ℝ) (hc : 0 ≤ c) (j : ℕ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hμ : Tendsto (fun i => empiricalGapSpanLaw j (φ i)) atTop (𝓝 μ)) :
    Tendsto (fun i =>
      (((Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime (φ i + 1))).filter
          fun x => j + 1 ≤ primesInWindow x ⌊c * Real.log ((φ i + 1 : ℕ) : ℝ)⌋₊).card : ℝ) /
        (((φ i + 1 : ℕ) : ℝ) * Real.log ((φ i + 1 : ℕ) : ℝ))) atTop
      (𝓝 (∫ p, min (max p.1 0) (max (c - max p.2 0) 0) ∂(μ : Measure (ℝ × ℝ)))) :=
  tendsto_primeWindowStartCount_of_tendsto_empiricalGapSpanLaw_clamp hc j hφ hμ

-- The limit law sees no negative spans.
example (j : ℕ) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hμ : Tendsto (fun i => empiricalGapSpanLaw j (φ i)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂(μ : Measure (ℝ × ℝ)), 0 ≤ p.2 :=
  ae_snd_nonneg_of_tendsto_empiricalGapSpanLaw j hμ

-- The empirical joint law averages over the indices `0, …, N`.
example (j N : ℕ) (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    ∫ p, f p ∂(empiricalGapSpanLaw j N : Measure (ℝ × ℝ)) =
      (∑ n ∈ range (N + 1), f (Erdos5.normalizedGap n, normalizedSpan n j)) / (N + 1) :=
  integral_empiricalGapSpanLaw j N f

-- `c = 0`: every window is empty, `A_N(0) = 0`, and the limit law contributes `0`.
example (N j : ℕ) : primeWindowStartCount 0 N ⌊(0 : ℝ) * Real.log N⌋₊ (j + 1) = 0 := by
  rw [zero_mul, Nat.floor_zero, primeWindowStartCount_eq_sum (Nat.zero_le N)]
  simp

example (μ : ProbabilityMeasure (ℝ × ℝ)) :
    ∫ p, min (max p.1 0) (max ((0 : ℝ) - max p.2 0) 0) ∂(μ : Measure (ℝ × ℝ)) = 0 := by
  have h : ∀ p : ℝ × ℝ, min (max p.1 0) (max ((0 : ℝ) - max p.2 0) 0) = 0 := fun p => by
    rw [max_eq_right (by linarith [le_max_right p.2 0] : (0 : ℝ) - max p.2 0 ≤ 0),
      min_eq_right (le_max_right _ _)]
  simp only [h, integral_zero]

-- `c = 0` in the unclamped form: the limit integral vanishes for every weak limit law.
example (j : ℕ) (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hμ : Tendsto (fun i => empiricalGapSpanLaw j (φ i)) atTop (𝓝 μ)) :
    ∫ p, min (max p.1 0) (max ((0 : ℝ) - p.2) 0) ∂(μ : Measure (ℝ × ℝ)) = 0 := by
  have h : ∫ p, min (max p.1 0) (max ((0 : ℝ) - p.2) 0) ∂(μ : Measure (ℝ × ℝ)) =
      ∫ _p, (0 : ℝ) ∂(μ : Measure (ℝ × ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_snd_nonneg_of_tendsto_empiricalGapSpanLaw j hμ] with p hp
    rw [max_eq_right (by linarith : (0 : ℝ) - p.2 ≤ 0), min_eq_right (le_max_right _ _)]
  rw [h, integral_zero]

-- `j = 0`: the span vanishes, so the bound and the count are those of `t-4ccffcb297`.
example (n : ℕ) : normalizedSpan n 0 = 0 := normalizedSpan_zero n

example (N H : ℕ) : primeWindowStartCount 0 N H 1 = nonemptyWindowStarts N H := rfl

example (N : ℕ) (hN : 2 ≤ N) (c : ℝ) (hc : 0 ≤ c) :
    |(nonemptyWindowStarts N ⌊c * Real.log N⌋₊ : ℝ) / (N * Real.log N) -
        (∑ n ∈ range N, min (Erdos5.normalizedGap n) c) / N| ≤
      c / N + (1 + c) / Real.log N := by
  have h := abs_primeWindowStartCount_sub_le hN hc 0
  simp only [normalizedSpan_zero, sub_zero, max_eq_left hc, zero_add] at h
  exact h

-- An explicit `j = 1` count. Starts run over `[p₀, p₂) = [2, 5)`; at least two primes are needed.
-- With `H = 3`: `(2, 5] ∋ 3, 5` and `(4, 7] ∋ 5, 7` qualify, `(3, 6]` holds only `5`.
example : primesInWindow 2 3 = 2 ∧ primesInWindow 3 3 = 1 ∧ primesInWindow 4 3 = 2 := by
  decide

example : primeWindowStartCount 0 2 3 2 = 2 := by
  rw [primeWindowStartCount, Nat.nth_prime_zero_eq_two, Nat.nth_prime_two_eq_five]
  decide

-- The same count from gaps `1, 2` and spans `p₂ - p₁ = 2`, `p₃ - p₂ = 2`: `min 1 1 + min 2 1 = 2`.
example : ∑ n ∈ range 2, min (primeGap n) (3 - followingPrimeSpan n 1) = 2 := by
  simp [sum_range_succ, primeGap, followingPrimeSpan, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

#print axioms ErdosSwarm.Erdos5.abs_min_scale_sub_le
#print axioms ErdosSwarm.Erdos5.abs_primeWindowStartCount_sub_le
#print axioms ErdosSwarm.Erdos5.tendsto_primeWindowStartCount_sub_gapSpanMean
#print axioms ErdosSwarm.Erdos5.integral_empiricalGapSpanLaw
#print axioms ErdosSwarm.Erdos5.tendsto_primeWindowStartCount_of_tendsto_empiricalGapSpanLaw_clamp
#print axioms ErdosSwarm.Erdos5.ae_snd_nonneg_of_tendsto_empiricalGapSpanLaw
#print axioms ErdosSwarm.Erdos5.tendsto_primeWindowStartCount_of_tendsto_empiricalGapSpanLaw
