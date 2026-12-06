import ErdosSwarm

/-! Root-import checks for signed gaps and odd returns in finite aliquot orbits. -/

namespace CheckOrbitGaps

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

example (k H : ℕ) : HasBuckDensityZero {n : ℕ | ∃ i j : ℕ, i < j ∧ j ≤ k ∧
    |(s^[j] n : ℤ) - s^[i] n| ≤ (H : ℤ) ∧ (s^[j] n ≠ s^[i] n ∨ i % 2 ≠ j % 2)} :=
  hasBuckDensityZero_aliquotBoundedGapSet k H

example (k : ℕ) : HasBuckDensityZero {n : ℕ | ∃ e ℓ : ℕ, Odd ℓ ∧ e + ℓ ≤ k ∧
    s^[e + ℓ] n = s^[e] n} :=
  hasBuckDensityZero_aliquotOddReturnSet k

example (H : ℕ) : aliquotBoundedGapSet 0 H = ∅ ∧ aliquotOddReturnSet 0 = ∅ := by
  constructor <;> apply Set.eq_empty_iff_forall_notMem.mpr
  · rintro n ⟨i, j, hij, hj, _⟩
    omega
  · rintro n ⟨e, ℓ, ⟨t, ht⟩, htime, _⟩
    omega

-- 4 → 3 attains the negative endpoint of the signed gap interval.
example : (s^[1] 4 : ℤ) - s^[0] 4 = -1 ∧ 4 ∈ aliquotBoundedGapSet 1 1 := by
  have h4 : s 4 = 3 := by decide
  exact ⟨by norm_num [h4], 0, 1, by decide, le_rfl, by norm_num [h4], Or.inl (by simp [h4])⟩

-- 40 → 50 → 43 gives a nonzero gap between two even times.
example : (s^[2] 40 : ℤ) - s^[0] 40 = 3 ∧ 40 ∈ aliquotBoundedGapSet 2 3 := by
  have h2 : s^[2] 40 = 43 := by decide
  exact ⟨by norm_num [h2], 0, 2, by decide, le_rfl, by norm_num [h2], Or.inl (by simp [h2])⟩

-- 25 → 6 → 6 enters at time one and returns one step later.
example : s 25 = 6 ∧ 25 ∉ aliquotOddReturnSet 1 ∧ 25 ∈ aliquotOddReturnSet 2 := by
  have h25 : s 25 = 6 := by decide
  refine ⟨h25, ?_, 1, 1, by decide, le_rfl, ?_⟩
  · rintro ⟨e, ℓ, ⟨t, ht⟩, htime, hret⟩
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ ℓ = 1 := by omega
    simp [h25] at hret
  · change s (s 25) = s 25
    rw [h25, _root_.Erdos955.s_six]

-- 220 → 284 → 220 repeats at two even times, as allowed at gap bound zero.
example : s 220 = 284 ∧ s^[2] 220 = s^[0] 220 ∧ 220 ∉ aliquotBoundedGapSet 2 0 := by
  have h220 : s 220 = 284 := by decide +kernel
  have h284 : s 284 = 220 := by decide +kernel
  have h2 : s^[2] 220 = 220 := by
    change s (s 220) = 220
    rw [h220, h284]
  refine ⟨h220, h2, ?_⟩
  rintro ⟨i, j, hij, hj, hdist, hdiff⟩
  have hpairs : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · norm_num [h220] at hdist
  · norm_num [h2] at hdiff
  · norm_num [h220, h2] at hdist

#print axioms hasBuckDensityZero_aliquotBoundedGapSet
#print axioms hasBuckDensityZero_aliquotOddReturnSet

end CheckOrbitGaps
