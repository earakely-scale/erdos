import ErdosSwarm

/-! Root-import checks for the weak law of `k`-prime spacings recovered from capped span sums,
and for the general characterization of weak convergence on `[0, ∞)` by `∫ min c x₊`. -/

open Filter Finset MeasureTheory Real ErdosSwarm.Erdos5
open scoped Topology

-- `S(n,k) = p_{n+k} - p_n`, normalized by `log n`.
example (n k : ℕ) : primeSpacing n k = Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n := rfl

example (n k : ℕ) : normalizedKSpan n k =
    ((Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log n := rfl

-- The empirical law samples `n ∈ {0, …, N}` uniformly; it never charges `(-∞, 0)`.
example (k N : ℕ) (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂(empiricalKSpanLaw k N : Measure ℝ) =
      (∑ n ∈ range (N + 1), f (normalizedKSpan n k)) / (N + 1) :=
  integral_empiricalKSpanLaw k N f

example (k N : ℕ) : (empiricalKSpanLaw k N : Measure ℝ) (Set.Iio 0) = 0 :=
  empiricalKSpanLaw_Iio_zero k N

-- General characterization: laws on `[0, ∞)` converge weakly iff all capped first moments do.
example (ν : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hν0 : ∀ n, (ν n : Measure ℝ) (Set.Iio 0) = 0) (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun n => ∫ x, min c (max x 0) ∂(ν n : Measure ℝ)) atTop
        (𝓝 (∫ x, min c (max x 0) ∂(μ : Measure ℝ))) :=
  tendsto_iff_forall_minTest_tendsto hν0 hμ0

-- Uniqueness: `c ↦ ∫ min c x₊` determines a probability law on `[0, ∞)`.
example (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    (h₁ : ρ₁ (Set.Iio 0) = 0) (h₂ : ρ₂ (Set.Iio 0) = 0)
    (h : ∀ c, 0 ≤ c → ∫ x, min c (max x 0) ∂ρ₁ = ∫ x, min c (max x 0) ∂ρ₂) : ρ₁ = ρ₂ :=
  eq_of_minTest_integral_eq h₁ h₂ h

-- The explicit finite bound, with the capped span sum unfolded.
example (N : ℕ) (hN : 2 ≤ N) (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    |((∑ n ∈ range N, min ⌊c * Real.log N⌋₊
          (Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n) : ℕ) : ℝ) / (N * Real.log N) -
        (∑ n ∈ range N, min c (normalizedKSpan n k)) / N| ≤
      c / N + (1 + c) / Real.log N :=
  abs_kSpanSum_sub_le hN hc k

-- Main theorem, both directions, with the capped span sum unfolded at `N = φ i + 1`.
example (k : ℕ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun i => empiricalKSpanLaw k (φ i)) atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i =>
          ((∑ n ∈ range (φ i + 1), min ⌊c * Real.log ((φ i + 1 : ℕ) : ℝ)⌋₊
              (Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n) : ℕ) : ℝ) /
            (((φ i + 1 : ℕ) : ℝ) * Real.log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (∫ t, min c (max t 0) ∂(μ : Measure ℝ))) :=
  tendsto_empiricalKSpanLaw_iff_kSpanSum k hφ hμ0

-- Main theorem with the capped sliding-window count of the task, unfolded with literal windows:
-- `W_k(0, φ i + 1, H) = ∑_{p_0 ≤ x < p_{φ i + 1}} min k #(primes in (x, x + H])`.
example (k : ℕ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun i => empiricalKSpanLaw k (φ i)) atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i =>
          ((∑ x ∈ Ico (Nat.nth Nat.Prime 0) (Nat.nth Nat.Prime (φ i + 1)),
              min k ((Ioc x (x + ⌊c * Real.log ((φ i + 1 : ℕ) : ℝ)⌋₊)).filter Nat.Prime).card :
                ℕ) : ℝ) /
            (((φ i + 1 : ℕ) : ℝ) * Real.log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (∫ t, min c (max t 0) ∂(μ : Measure ℝ))) :=
  tendsto_empiricalKSpanLaw_iff_cappedPrimeWindowCount k hφ hμ0

-- `k = 1` with the window count: the empirical gap law against windows containing a prime.
example (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun i => empiricalGapLaw (φ i)) atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i =>
          (cappedPrimeWindowCount 0 (φ i + 1) ⌊c * Real.log ((φ i + 1 : ℕ) : ℝ)⌋₊ 1 : ℝ) /
            (((φ i + 1 : ℕ) : ℝ) * Real.log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (∫ t, min c (max t 0) ∂(μ : Measure ℝ))) :=
  tendsto_empiricalKSpanLaw_iff_cappedPrimeWindowCount 1 hφ hμ0

-- `c = 0` for the window count: the window `(x, x]` is empty.
example (N k : ℕ) : cappedPrimeWindowCount 0 N ⌊(0 : ℝ) * Real.log N⌋₊ k = 0 := by
  simp [cappedPrimeWindowCount, primesInWindow]

-- Any count within `B · H` of the capped span sum has the same limits.
example (k : ℕ) (W : ℕ → ℕ → ℕ) (B : ℝ)
    (hW : ∀ N H, |(W N H : ℝ) - ((∑ n ∈ range N, min H (primeSpacing n k) : ℕ) : ℝ)| ≤ B * H)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun i => empiricalKSpanLaw k (φ i)) atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i => (W (φ i + 1) ⌊c * Real.log ((φ i + 1 : ℕ) : ℝ)⌋₊ : ℝ) /
            (((φ i + 1 : ℕ) : ℝ) * Real.log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (∫ t, min c (max t 0) ∂(μ : Measure ℝ))) :=
  tendsto_empiricalKSpanLaw_iff_of_abs_sub_le k hW hφ hμ0

-- `c = 0`: the horizon is `0`, every capped term vanishes, and so does the limit integral.
example (N k : ℕ) :
    (∑ n ∈ range N, min ⌊(0 : ℝ) * Real.log N⌋₊ (primeSpacing n k) : ℕ) = 0 := by
  simp

example (μ : ProbabilityMeasure ℝ) : ∫ t, min (0 : ℝ) (max t 0) ∂(μ : Measure ℝ) = 0 := by
  simp only [min_eq_left (le_max_right _ _), integral_zero]

-- `k = 1`: the span is the upstream prime gap and the law is the accepted `empiricalGapLaw`.
example (n : ℕ) : normalizedKSpan n 1 = Erdos5.normalizedGap n := rfl

example (N : ℕ) : empiricalKSpanLaw 1 N = empiricalGapLaw N := rfl

example (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (μ : ProbabilityMeasure ℝ)
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun i => empiricalGapLaw (φ i)) atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i =>
          ((∑ n ∈ range (φ i + 1), min ⌊c * Real.log ((φ i + 1 : ℕ) : ℝ)⌋₊ (primeGap n) : ℕ) :
              ℝ) / (((φ i + 1 : ℕ) : ℝ) * Real.log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (∫ t, min c (max t 0) ∂(μ : Measure ℝ))) :=
  tendsto_empiricalKSpanLaw_iff_kSpanSum 1 hφ hμ0

-- A point mass at `a ≥ 0`: the min test is `min c a`.
example (k : ℕ) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun i => empiricalKSpanLaw k (φ i)) atTop
        (𝓝 ⟨Measure.dirac a, inferInstance⟩) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i =>
          (cappedPrimeWindowCount 0 (φ i + 1) ⌊c * Real.log ((φ i + 1 : ℕ) : ℝ)⌋₊ k : ℝ) /
            (((φ i + 1 : ℕ) : ℝ) * Real.log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (min c a)) := by
  have h0 : (Measure.dirac a : Measure ℝ) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (by simpa using ha)]
  rw [tendsto_empiricalKSpanLaw_iff_cappedPrimeWindowCount k hφ
    (μ := ⟨Measure.dirac a, inferInstance⟩) h0]
  refine forall₂_congr fun c _ => ?_
  rw [ProbabilityMeasure.coe_mk, integral_dirac, max_eq_left ha]

-- A numerical example with `k = 2`, `N = 2`, `H = 3`: `S(0,2) = 5 - 2 = 3`, `S(1,2) = 7 - 3 = 4`,
-- so the capped sum is `min 3 3 + min 3 4 = 6`.
example : primeSpacing 0 2 = 3 ∧ primeSpacing 1 2 = 4 := by
  simp [primeSpacing, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

example : ∑ n ∈ range 2, min 3 (primeSpacing n 2) = 6 := by
  simp [sum_range_succ, primeSpacing, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]

#print axioms ErdosSwarm.Erdos5.eq_of_minTest_integral_eq
#print axioms ErdosSwarm.Erdos5.tendsto_iff_forall_minTest_tendsto
#print axioms ErdosSwarm.Erdos5.tendsto_empiricalKSpanLaw_iff_kSpanSum
#print axioms ErdosSwarm.Erdos5.tendsto_empiricalKSpanLaw_iff_of_abs_sub_le
#print axioms ErdosSwarm.Erdos5.tendsto_empiricalKSpanLaw_iff_cappedPrimeWindowCount
