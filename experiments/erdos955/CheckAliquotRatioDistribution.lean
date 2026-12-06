import ErdosSwarm

/-! # Root-import checks for the aliquot ratio distribution and the persistent range -/

namespace CheckAliquotRatioDistribution

open ErdosSwarm.Erdos955
open Erdos955 (s)
open Filter

example : ((⋂ k : ℕ, Set.range (s^[k])) ∩ {n : ℕ | Even n ∧ n ≤ s n}).HasDensity 0 :=
  hasDensity_zero_persistentAliquotRange_inter_even_nondeficient

-- The perfect number 6 witnesses its own membership at every iterate depth.
example : 6 ∈ persistentAliquotRange ∩ {n : ℕ | Even n ∧ n ≤ s n} := by
  refine ⟨Set.mem_iInter.mpr (fun k => ⟨6, Function.iterate_fixed Erdos955.s_six k⟩),
    by decide, Erdos955.s_six.ge⟩

private theorem zero_sublevel : {n : ℕ | aliquotRatio n ≤ 0} = {0, 1} := by
  ext n
  rcases le_or_gt n 1 with hn | hn
  · interval_cases n <;> simp [aliquotRatio, Erdos955.s_one]
  · have hr : 0 < aliquotRatio n :=
      div_pos (Nat.cast_pos.mpr (s_pos_of_one_lt hn)) (Nat.cast_pos.mpr (by omega))
    simp [hr.not_ge, hn.ne', (show n ≠ 0 by omega)]

example : ∃ F : ℝ → ℝ, Continuous F ∧
    ∀ t : ℝ, {n : ℕ | (s n : ℝ) / n ≤ t}.HasDensity (F t) :=
  exists_continuous_aliquotRatio_distribution

example : ∃ F : ℝ → ℝ, F 0 = 0 ∧ ContinuousAt F 1 ∧
    {n : ℕ | (s n : ℝ) / n ≤ 1}.HasDensity (F 1) := by
  obtain ⟨F, hc, hF⟩ := exists_continuous_aliquotRatio_distribution
  refine ⟨F, ?_, hc.continuousAt, hF 1⟩
  have h0 := hF 0
  rw [zero_sublevel] at h0
  exact tendsto_nhds_unique h0
    (Nat.hasDensity_zero_of_finite (Set.Finite.insert 0 (Set.finite_singleton 1)))

#print axioms exists_continuous_aliquotRatio_distribution
#print axioms hasDensity_zero_persistentAliquotRange_inter_even_nondeficient

end CheckAliquotRatioDistribution
