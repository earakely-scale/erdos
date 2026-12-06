import ErdosSwarm

/-! Root-import checks for the ratio and size bounds along a finite aliquot orbit. -/

namespace CheckAliquotGrowth

open ErdosSwarm.Erdos955
open Erdos955 (s)

example (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ∃ j ≤ k, (s (s^[j] n) : ℝ) / (s^[j] n : ℕ) + ε < (s n : ℝ) / n}.HasDensity 0 :=
  hasDensity_zero_aliquotRatioDropSet k hε

example {n k : ℕ} {ε : ℝ}
    (hn : n ∉ {a : ℕ | ∃ j ≤ k, (s (s^[j] a) : ℝ) / (s^[j] a : ℕ) + ε < (s a : ℝ) / a}) :
    ∀ j ≤ k, (n : ℝ) * (max 0 ((s n : ℝ) / n - ε)) ^ j ≤ (s^[j] n : ℝ) :=
  mul_pow_le_iterate_s_of_notMem_aliquotRatioDropSet hn

-- At horizon zero there is no strict drop, and the size bound holds with equality.
example {ε : ℝ} (hε : 0 < ε) : aliquotRatioDropSet 0 ε = ∅ := by
  ext n
  simp [aliquotRatioDropSet, hε.not_gt]

example (n : ℕ) (ε : ℝ) : (n : ℝ) * (max 0 (aliquotRatio n - ε)) ^ 0 = (s^[0] n : ℝ) := by
  simp

private theorem small_values : s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 1 ∧ s 3 = 1 ∧ s 4 = 3 := by decide +kernel

-- Along 4 → 3 → 1 the first drop is exactly 5/12. The second one is strictly larger.
example : aliquotRatio 4 - aliquotRatio (s^[1] 4) = 5 / 12 ∧
    4 ∉ aliquotRatioDropSet 1 (5 / 12) ∧ 4 ∈ aliquotRatioDropSet 2 (5 / 12) := by
  obtain ⟨_, h1, _, h3, h4⟩ := small_values
  refine ⟨?_, ?_, 2, le_rfl, ?_⟩
  · norm_num [aliquotRatio, h3, h4]
  · rintro ⟨j, hj, hdrop⟩
    interval_cases j <;> norm_num [aliquotRatio, h3, h4] at hdrop
  · norm_num [Function.iterate_succ_apply', aliquotRatio, h1, h3, h4]

-- The orbit 2 → 1 → 0 violates the time-two size bound at tolerance 1/4.
example : 2 ∈ aliquotRatioDropSet 2 (1 / 4) ∧ s^[2] 2 = 0 ∧
    (2 : ℝ) * (max 0 (aliquotRatio 2 - 1 / 4)) ^ 2 = 1 / 8 ∧
    ¬ ((2 : ℝ) * (max 0 (aliquotRatio 2 - 1 / 4)) ^ 2 ≤ (s^[2] 2 : ℝ)) := by
  obtain ⟨_, h1, h2, _, _⟩ := small_values
  refine ⟨⟨1, by decide, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Function.iterate_succ_apply', aliquotRatio, h1, h2]

#print axioms hasDensity_zero_aliquotRatioDropSet
#print axioms mul_pow_le_iterate_s_of_notMem_aliquotRatioDropSet

end CheckAliquotGrowth
