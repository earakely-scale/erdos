import ErdosSwarm

/-!
# Fixture: upper density of large normalized prime gaps (Erdős #5, #234)

Unconditional partial results on the distribution of `normalizedGap n = (p_{n+1} - p_n) / log n`,
restated with the Formal Conjectures `normalizedGap` (#5) and density operations (#234).
-/

open Filter

/-- (1) Large normalized gaps have upper density `O(1 / T)`. -/
example : ∃ C > (0 : ℝ), ∀ T > (0 : ℝ),
    ({n : ℕ | T ≤ _root_.Erdos5.normalizedGap n} : Set ℕ).upperDensity ≤ C / T :=
  ErdosSwarm.Erdos5.upperDensity_le_normalizedGap_le

/-- (2) Every diverging cutoff is exceeded on a set of natural density zero. -/
example : ∀ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop Filter.atTop →
    Set.HasDensity {n : ℕ | u n ≤ _root_.Erdos5.normalizedGap n} 0 :=
  ErdosSwarm.Erdos5.hasDensity_zero_le_normalizedGap

/-- (2) with `u n = log n`: gaps `p_{n+1} - p_n ≥ (log n)²` have density zero. -/
example : Set.HasDensity {n : ℕ | Real.log n ≤ _root_.Erdos5.normalizedGap n} 0 :=
  ErdosSwarm.Erdos5.hasDensity_zero_le_normalizedGap (fun n : ℕ => Real.log n)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- (2) with a cutoff that is negative at first and not monotone. -/
example : Set.HasDensity
    {n : ℕ | (n : ℝ) - 10 + (-1) ^ n ≤ _root_.Erdos5.normalizedGap n} 0 := by
  apply ErdosSwarm.Erdos5.hasDensity_zero_le_normalizedGap
  apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) - 11)
  · intro n
    have : (-1 : ℝ) ≤ (-1) ^ n := by
      rcases neg_one_pow_eq_or ℝ n with h | h <;> norm_num [h]
    linarith
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Finite Markov step: gaps `≥ (T/2) log N` among `n < N` with `N ≤ n²` are paid by `p_N`. -/
example {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    (((Finset.range N).filter
        (fun n => N ≤ n * n ∧ T ≤ _root_.Erdos5.normalizedGap n)).card : ℝ) *
      (T / 2 * Real.log N) ≤ Nat.nth Nat.Prime N :=
  ErdosSwarm.Erdos5.card_large_mul_log_le hT hN

/-- The FC partial density is the filtered count over `N`. -/
example (N : ℕ) :
    ({n : ℕ | 1 ≤ _root_.Erdos5.normalizedGap n} : Set ℕ).partialDensity Set.univ N =
      (((Finset.range N).filter
        (· ∈ ({n : ℕ | 1 ≤ _root_.Erdos5.normalizedGap n} : Set ℕ))).card : ℝ) / N :=
  ErdosSwarm.Erdos5.partialDensity_univ_eq _ N

/-- `normalizedGap 0 = normalizedGap 1 = 0` (`log 0 = log 1 = 0`), so `n = 0, 1` never count. -/
example : _root_.Erdos5.normalizedGap 0 = 0 ∧ _root_.Erdos5.normalizedGap 1 = 0 := by
  simp [_root_.Erdos5.normalizedGap]

#print axioms ErdosSwarm.Erdos5.upperDensity_le_normalizedGap_le
#print axioms ErdosSwarm.Erdos5.hasDensity_zero_le_normalizedGap
