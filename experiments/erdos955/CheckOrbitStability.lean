import ErdosSwarm

/-! Root-import checks for two-sided stability and positive-time aliquot returns. -/

namespace CheckOrbitStability

open ErdosSwarm.Erdos955
open Erdos955 (s)

example (h : type_of% @Erdos955.erdos_955) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | ∃ j ≤ k, ε ≤ |aliquotRatio (s^[j] n) - aliquotRatio n|}.HasDensity 0 :=
  hasDensity_zero_aliquotRatioDeviationSet h k hε

example (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | (∃ p > 0, s^[p] n = n) ∧
      ∃ j ≤ k, ε ≤ |aliquotRatio (s^[j] n) - aliquotRatio n|}.HasDensity 0 :=
  hasDensity_zero_periodic_aliquotRatioDeviationSet k hε

example (h : type_of% @Erdos955.erdos_955) (k : ℕ) :
    {n : ℕ | ∃ j, 0 < j ∧ j ≤ k ∧ s^[j] n = n}.HasDensity 0 :=
  hasDensity_zero_aliquotReturnSet h k

example {ε : ℝ} (hε : 0 < ε) :
    aliquotRatioDeviationSet 0 ε = ∅ ∧ aliquotReturnSet 0 = ∅ := by
  constructor <;> ext n <;> simp [aliquotRatioDeviationSet, aliquotReturnSet, hε.not_ge]

example {ε : ℝ} (hε : 0 < ε) : Function.periodicPts s ∩ aliquotRatioDeviationSet 0 ε = ∅ := by
  ext n
  simp [aliquotRatioDeviationSet, hε.not_ge]

example : aliquotRatioDeviationSet 0 0 = Set.univ := by
  ext n
  simp [aliquotRatioDeviationSet]

-- At the last time in the window, equality counts for a drop (4 → 3) and for a rise (10 → 8).
example : |aliquotRatio 3 - aliquotRatio 4| = 5 / 12 ∧
    4 ∈ aliquotRatioDeviationSet 1 (5 / 12) := by
  have h4 : s 4 = 3 := by decide
  have h3 : s 3 = 1 := by decide
  have heq : |aliquotRatio 3 - aliquotRatio 4| = 5 / 12 := by norm_num [aliquotRatio, h4, h3]
  exact ⟨heq, ⟨1, le_rfl, by simpa [h4] using heq.ge⟩⟩

example : aliquotRatio 8 - aliquotRatio 10 = 3 / 40 ∧
    10 ∈ aliquotRatioDeviationSet 1 (3 / 40) := by
  have h10 : s 10 = 8 := by decide
  have h8 : s 8 = 7 := by decide
  have heq : aliquotRatio 8 - aliquotRatio 10 = 3 / 40 := by norm_num [aliquotRatio, h10, h8]
  exact ⟨heq, ⟨1, le_rfl, by norm_num [h10, heq]⟩⟩

-- Both zero and the perfect number six return in one step. The ratio at six is constant.
example {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    0 ∈ aliquotReturnSet k ∧ 6 ∈ aliquotReturnSet k ∧
    6 ∈ Function.periodicPts s ∧ 6 ∉ aliquotRatioDeviationSet k ε := by
  refine ⟨⟨1, Nat.one_pos, hk, by decide⟩, ⟨1, Nat.one_pos, hk, Erdos955.s_six⟩,
    ⟨1, Nat.one_pos, Erdos955.s_six⟩, ?_⟩
  rintro ⟨j, _, hdev⟩
  rw [Function.iterate_fixed Erdos955.s_six j, sub_self, abs_zero] at hdev
  exact hε.not_ge hdev

private theorem h220 : s 220 = 284 := by decide +kernel
private theorem h284 : s 284 = 220 := by decide +kernel

-- The amicable pair first returns at time two.
example : 220 ∉ aliquotReturnSet 1 ∧ 220 ∈ aliquotReturnSet 2 ∧ 284 ∈ aliquotReturnSet 2 := by
  refine ⟨?_, ⟨2, by decide, le_rfl, ?_⟩, ⟨2, by decide, le_rfl, ?_⟩⟩
  · rintro ⟨j, hj, hj1, hret⟩
    have : j = 1 := by omega
    simp [this, h220] at hret
  · norm_num [Function.iterate_succ_apply', h220, h284]
  · norm_num [Function.iterate_succ_apply', h220, h284]

-- At time one the ratio difference equals the closed threshold, before the first return.
example : |aliquotRatio 284 - aliquotRatio 220| = 2016 / 3905 ∧
    220 ∈ Function.periodicPts s ∩ aliquotRatioDeviationSet 1 (2016 / 3905) := by
  have hd : |aliquotRatio 284 - aliquotRatio 220| = 2016 / 3905 := by
    norm_num [aliquotRatio, h220, h284]
  refine ⟨hd, ⟨2, by decide, ?_⟩, 1, le_rfl, ?_⟩
  · change s (s 220) = 220
    rw [h220, h284]
  · simpa [h220] using hd.ge

#print axioms hasDensity_zero_aliquotRatioDeviationSet
#print axioms hasDensity_zero_periodic_aliquotRatioDeviationSet
#print axioms hasDensity_zero_aliquotReturnSet

end CheckOrbitStability
