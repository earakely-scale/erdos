import ErdosSwarm

/-! Root-import checks for truncated gap moments recovered from nonempty prime windows. -/

open Filter Finset MeasureTheory Real ErdosSwarm.Erdos5
open scoped Topology

-- `B_N(c)` counts the starts `x ∈ [p₀, p_N)` whose window `(x, x + ⌊c log N⌋]` has a prime.
example (N H : ℕ) : nonemptyWindowStarts N H =
    ((Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime N)).filter
      fun x => 1 ≤ primesInWindow x H).card := rfl

-- The first claim, with `B_N(c)` unfolded.
example (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ =>
      (((Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime N)).filter
          fun x => 1 ≤ primesInWindow x ⌊c * Real.log N⌋₊).card : ℝ) / (N * Real.log N) -
        (∑ n ∈ range N, min (Erdos5.normalizedGap n) c) / N) atTop (𝓝 0) :=
  tendsto_nonemptyWindowStarts_sub_truncatedGapMean hc

-- The second claim, with `B_N(c)` unfolded at `N = φ j + 1`.
example (c : ℝ) (hc : 0 ≤ c) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (μ : ProbabilityMeasure ℝ) (hμ : Tendsto (fun j => empiricalGapLaw (φ j)) atTop (𝓝 μ)) :
    Tendsto (fun j =>
      (((Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime (φ j + 1))).filter
          fun x => 1 ≤ primesInWindow x ⌊c * Real.log ((φ j + 1 : ℕ) : ℝ)⌋₊).card : ℝ) /
        (((φ j + 1 : ℕ) : ℝ) * Real.log ((φ j + 1 : ℕ) : ℝ))) atTop
      (𝓝 (∫ t, min (max t 0) c ∂(μ : Measure ℝ))) :=
  tendsto_nonemptyWindowStarts_of_tendsto_empiricalGapLaw hc hφ hμ

-- The finite identity and the explicit error bound behind the first claim.
example (N H : ℕ) : nonemptyWindowStarts N H = ∑ n ∈ range N, min (primeGap n) H :=
  nonemptyWindowStarts_eq_sum N H

example (N : ℕ) (hN : 2 ≤ N) (c : ℝ) (hc : 0 ≤ c) :
    |(nonemptyWindowStarts N ⌊c * Real.log N⌋₊ : ℝ) / (N * Real.log N) -
        (∑ n ∈ range N, min (Erdos5.normalizedGap n) c) / N| ≤
      c / N + (1 + c) / Real.log N :=
  abs_nonemptyWindowStarts_sub_le hN hc

-- At `c = 0` every window is empty, `B_N(0) = 0`, and the limit law contributes `0`.
example (N : ℕ) : nonemptyWindowStarts N ⌊(0 : ℝ) * Real.log N⌋₊ = 0 := by
  rw [zero_mul, Nat.floor_zero, nonemptyWindowStarts_eq_sum]
  simp

example : Tendsto (fun N : ℕ =>
      (nonemptyWindowStarts N ⌊(0 : ℝ) * Real.log N⌋₊ : ℝ) / (N * Real.log N) -
        (∑ n ∈ range N, min (Erdos5.normalizedGap n) 0) / N) atTop (𝓝 0) :=
  tendsto_nonemptyWindowStarts_sub_truncatedGapMean le_rfl

example (μ : ProbabilityMeasure ℝ) : ∫ t, min (max t 0) (0 : ℝ) ∂(μ : Measure ℝ) = 0 := by
  simp

-- Endpoints: starts run over `[p₀, p₂) = [2, 5)`. The first prime `2` is a start, and its window
-- `(2, 4]` contains `3`. The window `(5, 7]` of `p₂ = 5` contains `7`, but `5` is not counted.
example : primesInWindow 2 2 = 1 ∧ primesInWindow 5 2 = 1 := by decide

example : nonemptyWindowStarts 2 2 = 3 := by
  rw [nonemptyWindowStarts, Nat.nth_prime_zero_eq_two, Nat.nth_prime_two_eq_five]
  decide

-- The same count from the gaps `1` and `2`: `min 1 2 + min 2 2 = 3`.
example : ∑ n ∈ range 2, min (primeGap n) 2 = 3 := by
  simp [sum_range_succ, primeGap, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

#print axioms ErdosSwarm.Erdos5.card_nonemptyWindow_fixed
#print axioms ErdosSwarm.Erdos5.nonemptyWindowStarts_eq_sum
#print axioms ErdosSwarm.Erdos5.abs_nonemptyWindowStarts_sub_le
#print axioms ErdosSwarm.Erdos5.tendsto_nonemptyWindowStarts_sub_truncatedGapMean
#print axioms ErdosSwarm.Erdos5.integral_empiricalGapLaw
#print axioms ErdosSwarm.Erdos5.tendsto_nonemptyWindowStarts_of_tendsto_empiricalGapLaw
