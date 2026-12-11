import ErdosSwarm

/-!
# The final leaf census in the 93/100 plan

On the five-point container `{0,1,2,3,4}` every rule is below threshold. Its
four-point subset `{0,1,2,3}` has one additive quadruple and eight ordered
progressions, four of which are constant.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap.Refinement.Accounting (active_sub card_quads quads)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap96 (progCount)
open scoped Classical

example {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live) :
    ((edgeFreeQuadruples P.graph X).card : ℝ) ≤ 1024 * X.card * (L : ℝ) ^ 3 :=
  final_quadruples hL hP hX

example {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) {X : Finset ℕ} (hX : X ⊆ P.live)
    {n₀ : ℝ} (hn : (X.card : ℝ) ≤ n₀) (h0 : 1024 * (L : ℝ) ^ 2 ≤ n₀) :
    (progCount X : ℝ) ^ 2 ≤ 39 * n₀ ^ 3 * L :=
  final_progressions hL hP hX hn h0

example (R : FinalRules) : FinalRules :=
  { R with quadruples := final_quadruples, progressions := final_progressions }

example (G : SimpleGraph ℕ) :
    (edgeFreeQuadruples G ∅).card = 0 ∧ progCount ∅ = 0 := by
  simp [edgeFreeQuadruples, additiveQuadruples, progCount]

private def smallState : State := ⟨∅, range 5, ∅, ∅⟩

private theorem missed_of_card_lt {s : State} {F : Faces} {k d : ℕ} {a : LinkAction}
    (h : F.card < d) : chooseQuery s F k d a = none := by
  unfold chooseQuery
  dsimp only
  split
  next hcan =>
    obtain ⟨p, hp⟩ := hcan
    exact (h.not_ge ((mem_filter.mp hp).2.trans (card_filter_le _ _))).elim
  next => rfl

private theorem smallLeaf : smallState.leaf ∈ leavesT (range 5) (Thresholds.final 1024) := by
  have ha : (active smallState).card ≤ 625 := calc
    _ ≤ (quads (range 5)).card := card_le_card (active_sub smallState)
    _ = (additiveQuadruples (range 5)).card := card_quads _
    _ ≤ (range 5 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5).card := card_filter_le _ _
    _ = 625 := by simp
  have stop : queryT smallState (Thresholds.final 1024) = none := by
    rw [queryT, List.findSome?_eq_none_iff]
    simp only [List.forall_mem_cons, id_eq]
    exact ⟨missed_of_card_lt (by decide), missed_of_card_lt (by decide),
      missed_of_card_lt (by decide), missed_of_card_lt (ha.trans_lt (by decide)),
      missed_of_card_lt (ha.trans_lt (by decide)), fun _ h => (List.not_mem_nil h).elim⟩
  have run (i : ℕ) : runT (range 5) (Thresholds.final 1024)
      (fun _ f => decide (f ⊆ (∅ : Finset ℕ))) i = (smallState, ∅) := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [runT, ih, stop]
  exact mem_image.mpr ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [IsSidon]⟩,
    by simp only [followT, run]⟩

example : (edgeFreeQuadruples smallState.leaf.graph (range 4)).card = 1 ∧
    progCount (range 4) = 8 := by
  have hind (q : Finset ℕ) : smallState.leaf.graph.IsIndepSet (q : Set ℕ) :=
    fun _ _ _ _ _ h => notMem_empty _ h.2
  rw [edgeFreeQuadruples, filter_eq_self.mpr (fun _ _ => hind _)]
  decide

example : ((edgeFreeQuadruples smallState.leaf.graph (range 4)).card : ℝ) ≤
      1024 * 4 * (1024 : ℝ) ^ 3 ∧
    (progCount (range 4) : ℝ) ^ 2 ≤ 39 * (1024 * (1024 : ℝ) ^ 2) ^ 3 * 1024 := by
  have hX : range 4 ⊆ smallState.leaf.live := range_mono (by decide : 4 ≤ 5)
  exact ⟨by simpa using final_quadruples (by decide) smallLeaf hX,
    final_progressions (by decide) smallLeaf hX (by norm_num) le_rfl⟩

/--
info: 'ErdosSwarm.Erdos530Gap93.final_quadruples' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_quadruples

/--
info: 'ErdosSwarm.Erdos530Gap93.final_progressions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_progressions
