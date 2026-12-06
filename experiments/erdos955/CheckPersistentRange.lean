import ErdosSwarm

/-! # Root-import checks for missing values of the iterated aliquot sum -/

namespace CheckPersistentRange

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)

example {M : ℕ} (hM : 0 < M) (D : Finset ℕ) (hdM : ∀ d ∈ D, d ∣ M)
    (he : ∀ d ∈ D, Even d) (hab : ∀ d ∈ D, d < s d) (k : ℕ) :
    ∑ d ∈ D, ((M / d).totient : ℝ) / M * (1 - ((d : ℝ) / s d) ^ k) ≤
      (Set.range (s^[k]))ᶜ.lowerDensity :=
  sum_le_lowerDensity_compl_range_iterate_s hM D hdM he hab k

example {M d : ℕ} (hM : 0 < M) (hdM : d ∣ M) (he : Even d) (hab : d < s d) :
    ({y : ℕ | M.gcd y = d} ∩ ⋂ k : ℕ, Set.range (s^[k])).HasDensity 0 :=
  hasDensity_zero_gcdClass_inter_persistentAliquotRange hM hdM he hab

example {M : ℕ} (hM : 0 < M) (D : Finset ℕ) (hdM : ∀ d ∈ D, d ∣ M)
    (he : ∀ d ∈ D, Even d) (hab : ∀ d ∈ D, d < s d) :
    (1 / (M : ℝ)) * ∑ d ∈ D, ((M / d).totient : ℝ) ≤
      (⋂ k : ℕ, Set.range (s^[k]))ᶜ.lowerDensity :=
  sum_totient_le_lowerDensity_compl_persistentAliquotRange hM D hdM he hab

-- At depth zero every integer is represented, and every class contributes zero.
example {M : ℕ} (hM : 0 < M) (D : Finset ℕ) (hdM : ∀ d ∈ D, d ∣ M)
    (he : ∀ d ∈ D, Even d) (hab : ∀ d ∈ D, d < s d) :
    0 ≤ (Set.range (s^[0]))ᶜ.lowerDensity := by
  simpa only [pow_zero, sub_self, mul_zero, sum_const_zero] using
    sum_le_lowerDensity_compl_range_iterate_s hM D hdM he hab 0

example : (Set.range (s^[0]))ᶜ = ∅ := by simp

-- For M = d = 12 and k = 2 the missing proportion is at least (1/12)(1 - (3/4)^2).
example : (7 / 192 : ℝ) ≤ (Set.range (s^[2]))ᶜ.lowerDensity := by
  have h := sum_le_lowerDensity_compl_range_iterate_s (by decide : 0 < 12) {12}
    (by simp) (by decide) (by decide +kernel) 2
  norm_num [Erdos955.s_twelve] at h
  exact h

example : (evenAbundantDivisors 5040).card = 40 ∧
    ∑ d ∈ evenAbundantDivisors 5040, (5040 / d).totient = 888 := by
  decide +kernel

example : (37 / 210 : ℝ) ≤ (⋂ k : ℕ, Set.range (s^[k]))ᶜ.lowerDensity :=
  thirty_seven_div_210_le_lowerDensity_compl_persistentAliquotRange

#print axioms sum_le_lowerDensity_compl_range_iterate_s
#print axioms hasDensity_zero_gcdClass_inter_persistentAliquotRange
#print axioms sum_totient_le_lowerDensity_compl_persistentAliquotRange
#print axioms thirty_seven_div_210_le_lowerDensity_compl_persistentAliquotRange

end CheckPersistentRange
