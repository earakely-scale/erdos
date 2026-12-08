import ErdosSwarm

/-! Root-import checks for the summed domination of the weak limits of the positive-order
spacing laws (Erdős #5): one constant `K`, independent of the number of orders, bounds
`∑_j ν_j ≤ K • volume`. No arithmetic hypothesis is assumed. -/

open Filter Finset MeasureTheory ErdosSwarm.Erdos5
open scoped Topology NNReal ENNReal

-- The law `μ_{k,N}` of `(p_(n+k) - p_n) / log n` at a uniformly sampled `n ∈ {0, …, N}`.
example (k N : ℕ) : (empiricalKSpanLaw k N : Measure ℝ) =
    ((PMF.uniformOfFinset (range (N + 1)) (by simp)).map fun n =>
      ((Nat.nth Nat.Prime (n + k) - Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log n).toMeasure :=
  rfl

-- Finite sums: one `K` for every `m`.
example : ∃ K : ℝ≥0, ∀ m : ℕ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    ∀ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ j < m, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) →
        ∑ j ∈ range m, (ν j : Measure ℝ) ≤ K • (volume : Measure ℝ) :=
  exists_sum_le_smul_volume

-- Countable sums, for simultaneous weak convergence of all orders.
example : ∃ K : ℝ≥0, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    ∀ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ j, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) →
        Measure.sum (fun j => (ν j : Measure ℝ)) ≤ K • (volume : Measure ℝ) :=
  exists_measure_sum_le_smul_volume

-- Both at once, with the same constant.
example : ∃ K : ℝ≥0,
    (∀ m : ℕ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ j < m, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) →
        ∑ j ∈ range m, (ν j : Measure ℝ) ≤ K • (volume : Measure ℝ)) ∧
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ j, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) →
        Measure.sum (fun j => (ν j : Measure ℝ)) ≤ K • (volume : Measure ℝ)) :=
  exists_spacingLimits_le_smul_volume

-- `m = 0`: the hypothesis is vacuous and the empty sum is zero.
example (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (ν : ℕ → ProbabilityMeasure ℝ) :
    ∃ K : ℝ≥0, ∑ j ∈ range 0, (ν j : Measure ℝ) ≤ K • (volume : Measure ℝ) := by
  obtain ⟨K, hK⟩ := exists_sum_le_smul_volume
  exact ⟨K, hK 0 φ hφ ν fun j hj => absurd hj (Nat.not_lt_zero j)⟩

-- `m = 1`: order one is the upstream `normalizedGap`, and its law is `empiricalGapLaw`.
example (n : ℕ) : normalizedKSpan n 1 = _root_.Erdos5.normalizedGap n := rfl

example (N : ℕ) : empiricalKSpanLaw 1 N = empiricalGapLaw N := rfl

example : ∃ K : ℝ≥0, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ ν₀ : ProbabilityMeasure ℝ,
    Tendsto (fun i => empiricalGapLaw (φ i)) atTop (𝓝 ν₀) →
      (ν₀ : Measure ℝ) ≤ K • (volume : Measure ℝ) := by
  obtain ⟨K, hK⟩ := exists_sum_le_smul_volume
  refine ⟨K, fun φ hφ ν₀ hν₀ => ?_⟩
  have h := hK 1 φ hφ (fun _ => ν₀) fun j hj => by
    obtain rfl : j = 0 := by omega
    exact hν₀
  simpa using h

-- Two orders on one interval: the limits of the gap law and of the order-two law share the
-- bound `K (b - a)` on `(a, b]`.
example : ∃ K : ℝ≥0, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ ν₀ ν₁ : ProbabilityMeasure ℝ,
    Tendsto (fun i => empiricalKSpanLaw 1 (φ i)) atTop (𝓝 ν₀) →
    Tendsto (fun i => empiricalKSpanLaw 2 (φ i)) atTop (𝓝 ν₁) →
    ∀ a b : ℝ, a ≤ b →
      (ν₀ : Measure ℝ) (Set.Ioc a b) + (ν₁ : Measure ℝ) (Set.Ioc a b) ≤
        ENNReal.ofReal (K * (b - a)) := by
  obtain ⟨K, hK⟩ := exists_sum_le_smul_volume
  refine ⟨K, fun φ hφ ν₀ ν₁ h₀ h₁ a b _ => ?_⟩
  have h := hK 2 φ hφ (fun j => if j = 0 then ν₀ else ν₁) fun j hj => by
    interval_cases j
    · simpa using h₀
    · simpa using h₁
  have hs := Measure.le_iff'.mp h (Set.Ioc a b)
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_range_succ, Finset.sum_range_one,
    Measure.coe_nnreal_smul_apply, Real.volume_Ioc] at hs
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
  simpa using hs

-- The orders `k = 1` (`3 → 5`) and `k = 2` (`2 → 5`) are both counted at `n ≤ 1`.
example : primeSpacing 1 1 = 2 ∧ primeSpacing 0 2 = 3 := by
  constructor <;> norm_num [primeSpacing, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

#print axioms ErdosSwarm.Erdos5.exists_allOrderSpacingBound
#print axioms ErdosSwarm.Erdos5.sum_le_smul_volume_of_allOrderSpacingBound
#print axioms ErdosSwarm.Erdos5.exists_spacingLimits_le_smul_volume
#print axioms ErdosSwarm.Erdos5.exists_sum_le_smul_volume
#print axioms ErdosSwarm.Erdos5.exists_measure_sum_le_smul_volume
