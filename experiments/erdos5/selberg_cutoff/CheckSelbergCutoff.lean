import ErdosSwarm

/-! Check the conditional prime-pair and Erdős–Ricci statements, and the first two
integer values of the sieve cutoff, through the repository's public import. -/

open Filter MeasureTheory
open ErdosSwarm.Erdos5

namespace CheckSelbergCutoff

example : FinitePrimePairSieveBound ↔
    ∀ X h R : ℕ, 0 < h → 2 ≤ R →
      (primePairCount X h : ℝ) ≤ (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h /
        Real.log ((R : ℝ) + 1) ^ 2 + (R : ℝ) ^ 48 := Iff.rfl

example (h : ℕ) : 1 ≤ primePairWeight h := one_le_primePairWeight h

example : primePairWeight 0 = 1 := by simp [primePairWeight]

example (H : ∀ X h R : ℕ, 0 < h → 2 ≤ R →
    (primePairCount X h : ℝ) ≤ (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h /
      Real.log ((R : ℝ) + 1) ^ 2 + (R : ℝ) ^ 48)
    (X h : ℕ) (hX : 2 ^ 100 ≤ X) (hh : 0 < h) :
    (primePairCount X h : ℝ) ≤ 80001 * primePairWeight h * X / Real.log X ^ 2 :=
  primePairCount_le_of_finiteSieveBound H hX hh

-- At the first admissible prefix the integer cutoff is two, and the unit shift has weight one.
example : Nat.nthRoot 100 (2 ^ 100) = 2 := Nat.nthRoot_pow (by decide) 2

example (H : FinitePrimePairSieveBound) :
    (primePairCount (2 ^ 100) 1 : ℝ) ≤ 80001 * ((2 ^ 100 : ℕ) : ℝ) / Real.log (2 ^ 100 : ℕ) ^ 2 := by
  have hunit : primePairWeight 1 = 1 := by simp [primePairWeight]
  simpa only [hunit, mul_one] using
    (primePairCount_le_of_finiteSieveBound H (X := 2 ^ 100) (h := 1) le_rfl Nat.zero_lt_one)

-- The strict upper endpoint of the cutoff interval is attained by the next integer root.
example : Nat.nthRoot 100 (3 ^ 100 - 1) = 2 :=
  Nat.nthRoot_eq_of_le_of_lt (by norm_num) (by norm_num)

example : Nat.nthRoot 100 (3 ^ 100) = 3 := Nat.nthRoot_pow (by decide) 3

example (H : ∀ X h R : ℕ, 0 < h → 2 ≤ R →
    (primePairCount X h : ℝ) ≤ (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h /
      Real.log ((R : ℝ) + 1) ^ 2 + (R : ℝ) ^ 48) :
    PrimePairBound primePairWeight 80001 :=
  primePairBound_of_finiteSieveBound H

example (H : FinitePrimePairSieveBound) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → (h : ℝ) ≤ Real.log X ^ 2 →
      (primePairCount X h : ℝ) ≤ 80001 * primePairWeight h * X / Real.log X ^ 2 :=
  primePairBound_of_finiteSieveBound H

example (H : ∀ X h R : ℕ, 0 < h → 2 ≤ R →
    (primePairCount X h : ℝ) ≤ (R : ℝ) + 8 * ((X : ℝ) + 1) * primePairWeight h /
      Real.log ((R : ℝ) + 1) ^ 2 + (R : ℝ) ^ 48) :
    type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci :=
  erdos_ricci_of_finiteSieveBound H

example (H : FinitePrimePairSieveBound) : 0 < volume _root_.Erdos5.limitPointSet :=
  erdos_ricci_of_finiteSieveBound H

#print axioms one_le_primePairWeight
#print axioms primePairCount_le_of_finiteSieveBound
#print axioms primePairBound_of_finiteSieveBound
#print axioms erdos_ricci_of_finiteSieveBound

end CheckSelbergCutoff
