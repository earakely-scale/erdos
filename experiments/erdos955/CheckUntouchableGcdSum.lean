import ErdosSwarm

/-! # Root-import checks for sums of disjoint untouchable gcd classes -/

namespace CheckUntouchableGcdSum

open ErdosSwarm.Erdos955 Finset
open Erdos955 (s)

example {M : ℕ} (hM : 0 < M) (D : Finset ℕ)
    (hdM : ∀ d ∈ D, d ∣ M) (he : ∀ d ∈ D, Even d) (hab : ∀ d ∈ D, d < s d) :
    ∑ d ∈ D, ((M / d).totient : ℝ) / M * (1 - (d : ℝ) / s d) ≤
      {y : ℕ | y.IsUntouchable}.lowerDensity :=
  sum_le_lowerDensity_untouchable hM D hdM he hab

example {M : ℕ} (hM : 0 < M) : 0 ≤ {y : ℕ | y.IsUntouchable}.lowerDensity := by
  simpa using sum_le_lowerDensity_untouchable hM ∅ (by simp) (by simp) (by simp)

private def D60 : Finset ℕ := {12, 20, 30, 60}

example : evenAbundantDivisors 60 = D60 := by decide +kernel

private theorem classSum60 :
    ∑ d ∈ D60, ((60 / d).totient : ℝ) / 60 * (1 - (d : ℝ) / s d) = 265 / 8316 := by
  have h : ∑ d ∈ D60, ((60 / d).totient : ℚ) / 60 * (1 - (d : ℚ) / s d) = 265 / 8316 := by
    decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_one,
    Rat.cast_natCast, Rat.cast_ofNat] using congrArg (fun x : ℚ => (x : ℝ)) h

example : (265 / 8316 : ℝ) ≤ {y : ℕ | y.IsUntouchable}.lowerDensity := by
  rw [← classSum60]
  exact sum_le_lowerDensity_untouchable (by decide : 0 < 60) D60
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Round each positive class contribution down in millionths, using natural division.
example : (evenAbundantDivisors 5040).card = 40 ∧
    ∑ d ∈ evenAbundantDivisors 5040,
      1000000 * (5040 / d).totient * (s d - d) / (5040 * s d) = 50171 := by
  decide +kernel

example : (1 / 20 : ℝ) ≤ {y : ℕ | y.IsUntouchable}.lowerDensity :=
  one_div_20_le_lowerDensity_untouchable

#print axioms sum_le_lowerDensity_untouchable
#print axioms one_div_20_le_lowerDensity_untouchable

end CheckUntouchableGcdSum
