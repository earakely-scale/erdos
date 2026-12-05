import ErdosSwarm

/-! # Root-import checks for untouchable numbers in Erdős #955 and #418 -/

namespace CheckUntouchableDensity

open ErdosSwarm.Erdos955 ErdosSwarm.Results
open Erdos955 (s)

example {m : ℕ} (hm : 0 < m) (he : Even m) (hab : m < s m) :
    1 / (m : ℝ) - 1 / (s m : ℝ) ≤ {y : ℕ | m ∣ y ∧ y.IsUntouchable}.lowerDensity :=
  sub_le_lowerDensity_untouchable_multiples hm he hab

example : s 12 = 16 := by decide +kernel
example : (1 / 12 - 1 / 16 : ℝ) = 1 / 48 := by norm_num

example : (1 / 48 : ℝ) ≤ {y : ℕ | y.IsUntouchable}.lowerDensity :=
  one_div_48_le_lowerDensity_untouchable

example : {y : ℕ | y.IsUntouchable} = (Set.range s)ᶜ :=
  setOf_isUntouchable_eq_compl_range_s

example : 0 < {y : ℕ | y.IsUntouchable}.lowerDensity ∧ {x | (s x).IsUntouchable} = ∅ :=
  ⟨erdos_418_variants_sigma, preimage_untouchable_eq_empty⟩

example : type_of% @Erdos418.erdos_418.variants.sigma := erdos_418_variants_sigma
example : type_of% @Erdos955.erdos_955.variants.empty_preimage := erdos_955_variants_empty_preimage

#print axioms sub_le_lowerDensity_untouchable_multiples
#print axioms one_div_48_le_lowerDensity_untouchable
#print axioms erdos_418_variants_sigma
#print axioms erdos_955_variants_empty_preimage

end CheckUntouchableDensity
