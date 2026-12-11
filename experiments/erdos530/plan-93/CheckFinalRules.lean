import ErdosSwarm

/-!
# Final refinement rules in the 93/100 plan for Erdős #530

The record bound is available at every admissible level. The assembled rules also
supply the final refinement input to the width estimate and to the probability bound.
-/

open ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

namespace CheckFinalRules

theorem final_rules : FinalRules := ErdosSwarm.Erdos530Gap93.final_rules

end CheckFinalRules

example {C I : Finset ℕ} {L : ℕ} {m A l : ℝ} (hL : 1024 ≤ L) (hm : 0 < m)
    (hC : (C.card : ℝ) ≤ A * m) (hl : 0 ≤ l) (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ))
    (hu : l * m ≤ ((followT C (Thresholds.final L) I).1.live.card : ℝ)) :
    ((followT C (Thresholds.final L) I).1.fixed.card : ℝ) ≤ recordFrac A l L * m :=
  final_rules.record hL hm hC hl hI hs hu

example (ht : TransferBudget) (hc : ContinuousLower) : FiniteWidth :=
  width_of_bounds final_rules incidence_packing group_window group_exclusion ht hc width_row

example (ho : OuterCover) (hw : FiniteWidth) (ht : LeafTail) {M : ℕ} (hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) :=
  large_event ho final_rules hw ht @count_rate hm

/--
info: 'ErdosSwarm.Erdos530Gap93.final_rules' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_rules
