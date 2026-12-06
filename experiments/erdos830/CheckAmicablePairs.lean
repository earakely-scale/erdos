import ErdosSwarm

/-! Root-import checks for the sublinear count of amicable pairs. -/

namespace CheckAmicablePairs

open ErdosSwarm.Erdos830
open Erdos830 (A)
open Erdos955 (s)
open Finset

example : type_of% @Erdos830.erdos_830.variants.erdos :=
  ErdosSwarm.Results.erdos_830_variants_erdos

example (a : ℕ) : ¬ IsAmicable a a := fun h => h.ne rfl

example : IsAmicable 220 284 := isAmicable_iff_aliquot.mpr (by decide +kernel)

-- Requiring the partner to lie in the interval first admits (220, 284) at 284.
example : A 283 = 0 ∧ A 284 = 1 := by
  have h283 : ((Icc 1 283).filter fun a =>
      a < s a ∧ s a ≤ 283 ∧ s (s a) = a) = ∅ := by decide +kernel
  have h284 : ((Icc 1 284).filter fun a =>
      a < s a ∧ s a ≤ 284 ∧ s (s a) = a) = {220} := by decide +kernel
  simp [A_eq_card_aliquot, h283, h284]

#print axioms A_le_card_aliquotReturnSet
#print axioms ErdosSwarm.Results.erdos_830_variants_erdos

end CheckAmicablePairs
