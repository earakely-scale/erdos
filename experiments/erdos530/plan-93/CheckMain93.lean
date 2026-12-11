import ErdosSwarm

/-!
# Checks for the 93/100 assembly from the edge rows (Erdős #530)

`visible_gap_93_of_edge_rows` is restated token for token and closed by the library theorem in
`Main93.lean`, as are `finite_width_of_edge_rows`, `outer_cover`, H2 `host_bounds`, H3
`host_of_events` and the G1c′ coverage `base_rows_of_edges` with `localRow_interior`.
`Plan.lean`'s one-line closing of `visible_gap_93` from `edge_rows` is replayed with the edge rows
as a hypothesis, and the assembly is checked against the accepted parts it combines.
-/

open ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

namespace CheckMain93

theorem visible_gap_93_of_edge_rows (h : EdgeRows) :
    ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N :=
  ErdosSwarm.Erdos530Gap93.visible_gap_93_of_edge_rows h

theorem finite_width_of_edge_rows (h : EdgeRows) : FiniteWidth :=
  ErdosSwarm.Erdos530Gap93.finite_width_of_edge_rows h

theorem outer_cover : OuterCover := ErdosSwarm.Erdos530Gap93.outer_cover

theorem base_rows_of_edges (h : EdgeRows) : BaseRows :=
  ErdosSwarm.Erdos530Gap93.base_rows_of_edges h

theorem localRow_interior {n i s : ℕ} (hs : 327 ≤ s) (hsn : s + 327 ≤ n) :
    localRow n i s = localRow n i 327 :=
  ErdosSwarm.Erdos530Gap93.localRow_interior hs hsn

theorem host_bounds (N : ℕ) (hN : 2 ^ 332 ≤ N) :
    let M := host93 N
    LargeHost M ∧ M ≤ 2 * N ∧ kappa * m M ≤ (93 / 100 : ℝ) * Real.sqrt N :=
  ErdosSwarm.Erdos530Gap93.host_bounds N hN

open MeasureTheory in
theorem host_of_events (N : ℕ) (hN : 2 ^ 332 ≤ N)
    (hbad : (deletionLaw (host (host93 N)) delta).real
      {ω | containsSidon (survivors (host93 N) ω) (target (host93 N))} <
        1 / ((host93 N : ℝ) + 1)) (hmass : type_of% @exact_size_mass) :
    ∃ B ⊆ host (2 * N), B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < (93 / 100 : ℝ) * Real.sqrt N :=
  ErdosSwarm.Erdos530Gap93.host_of_events N hN hbad hmass

end CheckMain93

/-- `Plan.lean`'s closing step, with the open `edge_rows` as a hypothesis. -/
example (edge_rows : EdgeRows) :
    ∀ N : ℕ, 2 ^ 332 ≤ N → (Erdos530FC.ell N : ℝ) < (93 / 100) * Real.sqrt N :=
  visible_gap_93_of_edge_rows edge_rows

/-- The width step is Lemma 7 with every input but the base rows already proved. -/
example (h : EdgeRows) : FiniteWidth :=
  width_of_bounds final_rules incidence_packing group_window group_exclusion transfer_budget
    (continuous_lower (stretch_rows (base_rows_of_edges h))) width_row

/-- The outer cover is C2 from K1 and C1. -/
example : OuterCover := outer_cover_of_parts @sample_cover
  (first_leaf_size incidence_packing group_window group_exclusion first_error)

/-- At the threshold `N = 2^332` the host is large and at most `2N`. -/
example : LargeHost (host93 (2 ^ 332)) ∧ host93 (2 ^ 332) ≤ 2 * 2 ^ 332 :=
  ⟨(host_bounds (2 ^ 332) le_rfl).1, (host_bounds (2 ^ 332) le_rfl).2.1⟩

/-- The kernel and the table vanish from radius `192`, and the depth is clipped at `135`. -/
example : K 192 = 0 ∧ pay 192 0 = 0 ∧ pay 7 400 = pay 7 135 :=
  ⟨K_eq_zero le_rfl, pay_eq_zero le_rfl 0, pay_deep (by norm_num)⟩

/-- At `n = 700` the interior image center `s = 350` has the row of `s = 327`. -/
example (i : ℕ) : localRow 700 i 350 = localRow 700 i 327 :=
  localRow_interior (by norm_num) (by norm_num)

/-- info: 'ErdosSwarm.Erdos530Gap93.visible_gap_93_of_edge_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.visible_gap_93_of_edge_rows

/-- info: 'CheckMain93.visible_gap_93_of_edge_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckMain93.visible_gap_93_of_edge_rows

/-- info: 'ErdosSwarm.Erdos530Gap93.finite_width_of_edge_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.finite_width_of_edge_rows

/-- info: 'ErdosSwarm.Erdos530Gap93.outer_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.outer_cover
