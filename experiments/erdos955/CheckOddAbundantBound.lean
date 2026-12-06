import ErdosSwarm

/-! # Strict cutoffs and the upper-density bound for odd abundant inputs -/

namespace CheckOddAbundantBound

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)
open scoped Classical

example (X : ℕ) :
    ∑ n ∈ (range X).filter Odd, (s n : ℝ) / n ≤ (X : ℝ) / 8 + 2 :=
  sum_aliquotRatio_odd_lt_le X

example (X : ℕ) :
    (((range X).filter (fun n => Odd n ∧ n < s n)).card : ℝ) ≤ (X : ℝ) / 8 + 2 := by
  have h : (range X).filter (fun n => Odd n ∧ n < s n) = (range X).filter (· ∈ oddAbundant) :=
    filter_congr (fun _ _ => Iff.rfl)
  rw [h]
  exact card_oddAbundant_lt_le X

example : {n : ℕ | Odd n ∧ n < s n}.upperDensity ≤ (1 / 8 : ℝ) :=
  upperDensity_oddAbundant_le_one_eighth

example : (Function.periodicPts s).upperDensity ≤ (1 / 8 : ℝ) :=
  upperDensity_periodicPts_le_one_eighth

example : (1 : ℕ) ∉ oddAbundant := by
  rintro ⟨_, h⟩
  rw [Erdos955.s_one] at h
  omega

private theorem aliquot_945 : s 945 = 975 := by decide +kernel

private theorem witness_945 : Odd 945 ∧ 945 < s 945 := by
  rw [aliquot_945]
  decide

example : 945 ∉ (range 945).filter (· ∈ oddAbundant) := by
  intro h
  exact (Nat.lt_irrefl 945) (mem_range.mp (mem_filter.mp h).1)

example : 945 ∈ (range 946).filter (· ∈ oddAbundant) :=
  mem_filter.mpr ⟨mem_range.mpr (by decide), witness_945⟩

#print axioms sum_aliquotRatio_odd_lt_le
#print axioms card_oddAbundant_lt_le
#print axioms upperDensity_oddAbundant_le_one_eighth
#print axioms upperDensity_periodicPts_le_one_eighth

end CheckOddAbundantBound
