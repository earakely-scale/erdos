import ErdosSwarm

/-!
# Checks for the width brief W of the 93/100 plan (Erdős #530)

`width_of_bounds` is restated token for token from `Plan.lean` and closed by the library theorem
in `Width.lean`; its use in `finite_width` is replayed. The examples restate `FiniteWidth`,
the certified radius of Wa, the seed width Wb, and the two numerical facts of the grid case:
`β - 2δ = 1/4320` and `ρ² = 1/3600`.
-/

open ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

theorem width_of_bounds' (_hr : FinalRules) (_hp : IncidencePacking) (_hg : GroupWindow)
    (_hx : type_of% @group_exclusion) (_ht : TransferBudget) (_hc : ContinuousLower)
    (_hw : type_of% @width_row) : FiniteWidth :=
  width_of_bounds _hr _hp _hg _hx _ht _hc _hw

/-- The plan's use: `FiniteWidth` from the seven inputs, with the proved rows plugged in. -/
example (hr : FinalRules) (hp : IncidencePacking) (ht : TransferBudget) (hc : ContinuousLower) :
    FiniteWidth :=
  width_of_bounds hr hp group_window group_exclusion ht hc width_row

/-- `FiniteWidth` written out. -/
example (hw : FiniteWidth) {M : ℕ} (hm : LargeHost M) {C : Finset ℕ} (hC : C ⊆ host M)
    (hcard : (C.card : ℝ) ≤ capA * m M) (P : Leaf)
    (hP : P ∈ leavesT C (Thresholds.final lastLevel))
    (hret : (target M : ℝ) ≤ P.fixed.card + (P.graph.induce (P.live : Set ℕ)).indepNum) :
    ((P.graph.induce (P.live : Set ℕ)).indepNum : ℝ) + (delta : ℝ) *
        ((P.live.card : ℝ) - (P.graph.induce (P.live : Set ℕ)).indepNum) < (1 + eta) * m M :=
  hw hm hC hcard P hP hret

/-- Wa. A certified radius within `ρ` of `1/b` for every `0 < b ≤ 5/6`. -/
example {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 5 / 6) :
    ∃ n : ℕ, 288 ≤ n ∧ 8 ∣ n ∧ |(n : ℝ) / 240 - 1 / b| ≤ rho :=
  WidthProof.nearest_radius hb hb1

/-- Wa at `b = 5/6`: the radius `n/240 = 6/5` itself. -/
example : |((288 : ℕ) : ℝ) / 240 - 1 / (5 / 6)| ≤ rho := by norm_num [rho]

/-- Wb. Seed width of an independent subset of a final leaf's live set. -/
example (hr : FinalRules) (hg : GroupWindow) {M : ℕ} (hm : LargeHost M) {C : Finset ℕ}
    (hC : C ⊆ host M) (hcard : (C.card : ℝ) ≤ capA * m M) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final lastLevel)) {S : Finset ℕ} (hSU : S ⊆ P.live)
    (hind : P.graph.IsIndepSet (S : Set ℕ)) : (S.card : ℝ) ≤ (1 + eta / 2) * m M :=
  WidthProof.seed_width hr hg hm hC hcard hP hSU hind

/-- The grid case is tight: `β - 2δ = 1/4320 = (6/5)⁻¹ ρ²`. -/
example : beta - 2 * (delta : ℝ) = 1 / 4320 ∧ rho ^ 2 = 1 / 3600 := by
  refine ⟨?_, ?_⟩
  · show beta - 2 * (29243 / 216000 : ℝ) = 1 / 4320
    norm_num [beta]
  · norm_num [rho]

/-- info: 'ErdosSwarm.Erdos530Gap93.width_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms width_of_bounds

/-- info: 'width_of_bounds'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms width_of_bounds'

/-- info: 'ErdosSwarm.Erdos530Gap93.WidthProof.seed_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WidthProof.seed_width

/-- info: 'ErdosSwarm.Erdos530Gap93.WidthProof.width_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WidthProof.width_error
