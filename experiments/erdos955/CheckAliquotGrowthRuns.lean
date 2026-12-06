import ErdosSwarm

/-! Root-import checks for finite runs of aliquot growth. -/

namespace CheckAliquotGrowthRuns

open ErdosSwarm.Erdos955
open Erdos955 (s)
open scoped symmDiff

example {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) :
    ({n : ℕ | c * (n : ℝ) < s n} ∆
      {n : ℕ | ∀ j < k, c * (s^[j] n : ℕ) < (s^[j + 1] n : ℝ)}).HasDensity 0 ∧
    ({n : ℕ | c * (n : ℝ) < s n} ∆
      {n : ℕ | ∀ j, 0 < j → j ≤ k → c ^ j * (n : ℝ) < (s^[j] n : ℝ)}).HasDensity 0 :=
  hasDensity_zero_aliquotGrowth_symmDiff hk hc

example (F : ℝ → ℝ) (hF : ∀ t : ℝ, {n : ℕ | (s n : ℝ) / n ≤ t}.HasDensity (F t))
    {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 ≤ c) :
    (aliquotStepGrowthSet k c).HasDensity (1 - F c) ∧
    (aliquotPowerGrowthSet k c).HasDensity (1 - F c) :=
  hasDensity_aliquotGrowth_of_sublevel hk hc (hF c)

example {k : ℕ} (hk : 0 < k) :
    {n : ℕ | ∀ j < k, s^[j] n < s^[j + 1] n}.HasDensity {n : ℕ | n < s n}.upperDensity :=
  hasDensity_strictly_increasing_aliquot_iterates hk

-- The first comparison in each test already excludes the zero input.
example {k : ℕ} (hk : 0 < k) (c : ℝ) :
    ¬ c * (0 : ℝ) < s 0 ∧ 0 ∉ aliquotStepGrowthSet k c ∧ 0 ∉ aliquotPowerGrowthSet k c := by
  have hzero : s 0 = 0 := by decide
  refine ⟨by simp [hzero], fun h => ?_, fun h => ?_⟩
  · simpa [hzero] using h 0 hk
  · simpa [hzero] using h 1 Nat.one_pos hk

-- At horizon one all three tests coincide exactly.
example (c : ℝ) : aliquotStepGrowthSet 1 c = {n : ℕ | c * (n : ℝ) < s n} ∧
    aliquotPowerGrowthSet 1 c = {n : ℕ | c * (n : ℝ) < s n} := by
  constructor
  · ext n
    simp [aliquotStepGrowthSet]
  · ext n
    constructor
    · intro hn
      simpa using hn 1 Nat.one_pos le_rfl
    · intro hn j hj hjk
      have : j = 1 := by omega
      simpa [this] using hn

-- At c=0 only the starting values 0 and 1 have zero initial ratio.
example {k : ℕ} (hk : 0 < k) :
    (aliquotStepGrowthSet k 0).HasDensity 1 ∧ (aliquotPowerGrowthSet k 0).HasDensity 1 := by
  have hzero : {n : ℕ | aliquotRatio n ≤ 0} = {0, 1} := by
    ext n
    rcases le_or_gt n 1 with hn | hn
    · interval_cases n <;> simp [aliquotRatio, Erdos955.s_one]
    · have hr : 0 < aliquotRatio n :=
        div_pos (Nat.cast_pos.mpr (s_pos_of_one_lt hn)) (Nat.cast_pos.mpr (by omega))
      simp [hr.not_ge, hn.ne', (show n ≠ 0 by omega)]
  have hd : {n : ℕ | aliquotRatio n ≤ 0}.HasDensity 0 := by
    rw [hzero]
    exact Nat.hasDensity_zero_of_finite (Set.Finite.insert 0 (Set.finite_singleton 1))
  simpa using hasDensity_aliquotGrowth_of_sublevel hk le_rfl hd

-- The terminating orbit 2 → 1 → 0 succeeds once at c=0 and fails at time two.
example : 2 ∈ aliquotStepGrowthSet 1 0 ∧ 2 ∉ aliquotPowerGrowthSet 2 0 := by
  refine ⟨?_, fun h => ?_⟩
  · simp [aliquotStepGrowthSet, Erdos955.s_two]
  · have h2 := h 2 (by decide) le_rfl
    norm_num [Function.iterate_succ_apply', Erdos955.s_two, Erdos955.s_one] at h2

-- The fixed orbit of 6 fails both strict tests at its first step.
example {k : ℕ} (hk : 0 < k) : 6 ∉ aliquotStepGrowthSet k 1 ∧
    6 ∉ aliquotPowerGrowthSet k 1 := by
  constructor
  · intro h
    simpa [Erdos955.s_six] using h 0 hk
  · intro h
    simpa [Erdos955.s_six] using h 1 Nat.one_pos hk

-- Along 12 → 16 → 15 → 9 the successive-step and power tests first fail
-- at different times, although the initial input is abundant.
example : 12 < s 12 ∧ 12 ∉ aliquotStepGrowthSet 2 1 ∧
    12 ∈ aliquotPowerGrowthSet 2 1 ∧ 12 ∉ aliquotPowerGrowthSet 3 1 := by
  have h16 : s 16 = 15 := by decide +kernel
  have h15 : s 15 = 9 := by decide +kernel
  refine ⟨by decide +kernel, fun h => ?_, ?_, fun h => ?_⟩
  · have h1 := h 1 (by decide)
    norm_num [Function.iterate_succ_apply', Erdos955.s_twelve, h16] at h1
  · intro j hj hjk
    interval_cases j <;> norm_num [Function.iterate_succ_apply', Erdos955.s_twelve, h16]
  · have h3 := h 3 (by decide) le_rfl
    norm_num [Function.iterate_succ_apply', Erdos955.s_twelve, h16, h15] at h3

#print axioms hasDensity_zero_aliquotGrowth_symmDiff
#print axioms hasDensity_aliquotGrowth_of_sublevel
#print axioms exists_continuous_aliquotGrowth_distribution
#print axioms hasDensity_strictly_increasing_aliquot_iterates

end CheckAliquotGrowthRuns
