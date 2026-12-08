import ErdosSwarm

/-!
# Checks for the 47/50 deletion probabilities

Both plan statements use only the root import. The size checks cover the empty
host and retention of eight points from a host of size nine.
-/

namespace ErdosSwarm.Erdos530Gap94

open MeasureTheory ErdosSwarm.Erdos530Gap

example (_h : Erdos530Gap78.IndepTail) (_ht : type_of% @tilt_rate) :
    LeafTail := leaf_tail _h _ht

example : LeafTail := leaf_tail Erdos530Gap78.indepTail_holds @tilt_rate

example (N : ℕ) :
    let M := host94 N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) delta).real {ω | (survivors M ω).card = N} :=
  exact_size_mass N

example : (deletionLaw (host 0) delta).real {ω | (survivors 0 ω).card = 0} = 1 := by
  apply le_antisymm measureReal_le_one
  have hM : host94 0 = 0 := by norm_num [host94]
  have h := exact_size_mass 0
  rw [hM] at h
  simpa only [Nat.cast_zero, zero_add, div_one] using h

example : 1 / 10 ≤ (deletionLaw (host 9) delta).real {ω | (survivors 9 ω).card = 8} := by
  have hM : host94 8 = 9 := by norm_num [host94, q, delta]
  have h := exact_size_mass 8
  rw [hM] at h
  norm_num at h ⊢
  exact h

#print axioms tilt_rate
#print axioms leaf_tail
#print axioms exact_size_mass

end ErdosSwarm.Erdos530Gap94
