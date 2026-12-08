import ErdosSwarm

/-!
Fixture for `ErdosSwarm/Erdos5GapMassProfile.lean`. It imports only the library root.

For a sieve constant `K` and a cutoff `c`, put `A = 1 + K c`, `D = 1 + 2 K (c - 1)` and
`b_K(c) = D / (A + √(A² - 2D))`. One subsequence of prefixes serves every cutoff
`c > 1 - 1 / (2K)`: its empirical proportions of normalized gaps in `(0, c)` converge, and the
limit is at least `b_K(c) > 0`. The limit points in `(0, c)` have measure at least `b_K(c) / K`.
Both results depend on the sieve constant `K`. The bound is positive exactly when the cutoff
exceeds `1 - 1 / (2K)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

-- The simultaneous claim along one subsequence, with `b_K(c)` written out.
example (K : ℝ≥0) (hK : ErdosSwarm.Erdos5.SieveBound K) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => ErdosSwarm.Erdos5.empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      ∀ c : ℝ, 0 ≤ c → 1 - 1 / (2 * (K : ℝ)) < c →
        Tendsto (fun k => (ErdosSwarm.Erdos5.empiricalGapLaw (φ k) : Measure ℝ).real (Ioo 0 c))
          atTop (𝓝 ((μ : Measure ℝ).real (Ioo 0 c))) ∧
        0 < (1 + 2 * (K : ℝ) * (c - 1)) /
          ((1 + K * c) + Real.sqrt ((1 + K * c) ^ 2 - 2 * (1 + 2 * K * (c - 1)))) ∧
        (1 + 2 * (K : ℝ) * (c - 1)) /
          ((1 + K * c) + Real.sqrt ((1 + K * c) ^ 2 - 2 * (1 + 2 * K * (c - 1)))) ≤
          (μ : Measure ℝ).real (Ioo 0 c) :=
  ErdosSwarm.Erdos5.exists_tendsto_gapMassProfile hK

-- The volume claim, for every cutoff `c ≥ 0`.
example (K : ℝ≥0) (hK : ErdosSwarm.Erdos5.SieveBound K) (c : ℝ) (hc : 0 ≤ c) :
    ENNReal.ofReal ((1 + 2 * (K : ℝ) * (c - 1)) /
        ((1 + K * c) + Real.sqrt ((1 + K * c) ^ 2 - 2 * (1 + 2 * K * (c - 1)))) / K) ≤
      volume (Erdos5.limitPointSet ∩ Ioo 0 c) :=
  ErdosSwarm.Erdos5.le_volume_limitPointSet_inter_Ioo_gapMassProfile hK hc

-- Positive volume above the strict cutoff threshold `1 - 1 / (2K)`.
example (K : ℝ≥0) (hK : ErdosSwarm.Erdos5.SieveBound K) (c : ℝ)
    (hc : 1 - 1 / (2 * (K : ℝ)) < c) :
    0 < volume (Erdos5.limitPointSet ∩ Ioo 0 c) :=
  ErdosSwarm.Erdos5.volume_limitPointSet_inter_Ioo_pos hK hc

-- Unconditionally, for some sieve constant.
example : ∃ K : ℝ≥0, ErdosSwarm.Erdos5.SieveBound K ∧ ∀ c : ℝ, 1 - 1 / (2 * (K : ℝ)) < c →
    0 < volume (Erdos5.limitPointSet ∩ Ioo 0 c) :=
  ErdosSwarm.Erdos5.exists_sieveBound_volume_limitPointSet_inter_Ioo_pos

-- The bound is positive exactly above the threshold.
example (K c : ℝ) (hK : 0 < K) (hc : 0 ≤ c) :
    0 < ErdosSwarm.Erdos5.gapMassProfile K c ↔ 1 - 1 / (2 * K) < c :=
  ErdosSwarm.Erdos5.gapMassProfile_pos_iff hK hc

-- At `c = 1` it is the sharp constant `1 / (K + 1 + √((K + 1)² - 2))` of t-cfff71af76.
example (K : ℝ≥0) :
    ErdosSwarm.Erdos5.gapMassProfile K 1 = 1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2)) :=
  ErdosSwarm.Erdos5.gapMassProfile_one K

-- The volume claim at `c = 1` recovers `le_volume_limitPointSet_inter_Ioo_zero_one_sharp`.
example (K : ℝ≥0) (hK : ErdosSwarm.Erdos5.SieveBound K) :
    ENNReal.ofReal (1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2)) / K) ≤
      volume (Erdos5.limitPointSet ∩ Ioo 0 1) := by
  have h := ErdosSwarm.Erdos5.le_volume_limitPointSet_inter_Ioo_gapMassProfile hK zero_le_one
  rwa [ErdosSwarm.Erdos5.gapMassProfile_one] at h

-- At `K = 1/2`: `b = 1/2` at `c = 1`, and `b = 1` at `c = 3` (the law is uniform on `[0, 2]`).
example : ErdosSwarm.Erdos5.gapMassProfile (1 / 2) 1 = 1 / 2 := by
  rw [ErdosSwarm.Erdos5.gapMassProfile,
    show ((1 : ℝ) + 1 / 2 * 1) ^ 2 - 2 * (1 + 2 * (1 / 2) * (1 - 1)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : ErdosSwarm.Erdos5.gapMassProfile (1 / 2) 3 = 1 := by
  rw [ErdosSwarm.Erdos5.gapMassProfile,
    show ((1 : ℝ) + 1 / 2 * 3) ^ 2 - 2 * (1 + 2 * (1 / 2) * (3 - 1)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

#print axioms ErdosSwarm.Erdos5.exists_tendsto_gapMassProfile
#print axioms ErdosSwarm.Erdos5.le_volume_limitPointSet_inter_Ioo_gapMassProfile
#print axioms ErdosSwarm.Erdos5.volume_limitPointSet_inter_Ioo_pos
#print axioms ErdosSwarm.Erdos5.exists_sieveBound_volume_limitPointSet_inter_Ioo_pos
#print axioms ErdosSwarm.Erdos5.gapMassProfile_one
