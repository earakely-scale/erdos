import ErdosSwarm

/-!
# Checks for the final union bound in the 93/100 plan for Erdős #530

The retained-leaf filter includes equality at the deletion target. The empty container
has no retained leaf for a positive target, while at target zero every leaf is retained.
-/

open Finset ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

example (hr : FinalRules) {M : ℕ} (hm : LargeHost M) {C : Finset ℕ}
    (hC : (C.card : ℝ) ≤ capA * m M) {P : Leaf} (hP : P ∈ retainedLeaves M C) :
    P.fixed ⊆ C ∧ (17 / 20 : ℝ) * m M ≤ P.live.card ∧
      (P.fixed.card : ℝ) ≤ finalFrac * m M :=
  retained_leaf_bounds hr hm hC hP

example (hr : FinalRules) {M : ℕ} (hm : LargeHost M) {C : Finset ℕ}
    (hC : (C.card : ℝ) ≤ capA * m M) :
    ((retainedLeaves M C).card : ℝ) ≤
      Real.exp (finalFrac * m M * (1 + Real.log (capA / finalFrac))) :=
  retained_leaf_count hr hm hC

example (ho : OuterCover) (hr : FinalRules) (hw : FiniteWidth) (ht : LeafTail)
    (hc : type_of% @count_rate) {M : ℕ} (hm : LargeHost M) :
    (deletionLaw (host M) delta).real {ω | containsSidon (survivors M ω) (target M)} <
      1 / ((M : ℝ) + 1) :=
  large_event ho hr hw ht hc hm

example {M : ℕ} (hk : 0 < target M) : retainedLeaves M ∅ = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro P hP
  obtain ⟨hP, hkeep⟩ := mem_filter.mp hP
  obtain ⟨I, _, rfl⟩ := mem_image.mp hP
  let P := (followT ∅ (Thresholds.final lastLevel) I).1.leaf
  change target M ≤ P.fixed.card + (P.graph.induce (P.live : Set ℕ)).indepNum at hkeep
  obtain ⟨J, hJ, _, hcard⟩ := Erdos530Gap78.exists_indep_card_eq P.graph P.live
  rw [← hcard] at hkeep
  have hpos := hk.trans_le (hkeep.trans (Nat.add_le_add_left (card_le_card hJ) _))
  simp [P, followT, Refinement.steps, runT, Refinement.State.leaf] at hpos

example (C : Finset ℕ) : retainedLeaves 0 C = leavesT C (Thresholds.final lastLevel) := by
  classical
  simp [retainedLeaves, target, seedSize]

/--
info: 'ErdosSwarm.Erdos530Gap93.retained_leaf_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms retained_leaf_bounds

/--
info: 'ErdosSwarm.Erdos530Gap93.retained_leaf_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms retained_leaf_count

/--
info: 'ErdosSwarm.Erdos530Gap93.large_event' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms large_event
