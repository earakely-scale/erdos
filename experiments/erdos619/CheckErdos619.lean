import ErdosSwarm

/-!
# Fixture for Erdős #619 `variants.add_edges_diam_three`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks
that the stronger module lemma needs neither connectedness nor `3`: the empty graph on `Fin 3`
(disconnected) gets a triangle-free supergraph of diameter `≤ 2`, and the set whose infimum is
`minNewEdges r G` is nonempty for every `r ≥ 2`.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos619.erdos_619.variants.add_edges_diam_three :=
  ErdosSwarm.Results.erdos_619_variants_add_edges_diam_three

-- The literal FC statement (FC 619.lean:88-91, `open SimpleGraph`, `namespace Erdos619`).

open SimpleGraph

namespace Erdos619

theorem check_add_edges_diam_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hG' : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 3 := by
  exact ErdosSwarm.Erdos619.add_edges_diam_three G hG hG'

theorem check_add_edges_diam_three' {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hG' : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 3 := by
  exact ErdosSwarm.Results.erdos_619_variants_add_edges_diam_three G hG hG'

/-- The disconnected empty graph on `Fin 3` has a triangle-free supergraph of diameter `≤ 2`. -/
example : ∃ H : SimpleGraph (Fin 3), ⊥ ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 2 :=
  ErdosSwarm.Erdos619.exists_le_cliqueFree_ediam_le_two ⊥ (cliqueFree_bot (by norm_num))

/-- For a triangle-free `G` on a finite type and `r ≥ 2`, the set in the definition of
`minNewEdges r G` is nonempty, so the infimum is attained by a supergraph. -/
example {V : Type*} [Fintype V] (G : SimpleGraph V) (hG' : G.CliqueFree 3) {r : ℕ}
    (hr : 2 ≤ r) :
    {k | ∃ H : SimpleGraph V,
      G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ r ∧ (H \ G).edgeSet.ncard = k}.Nonempty := by
  obtain ⟨H, hGH, hH, hd⟩ := ErdosSwarm.Erdos619.exists_le_cliqueFree_ediam_le_two G hG'
  exact ⟨_, H, hGH, hH, hd.trans (by exact_mod_cast hr), rfl⟩

end Erdos619

/-- info: 'ErdosSwarm.Erdos619.cliqueFree_sup_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos619.cliqueFree_sup_edge

/-- info: 'ErdosSwarm.Erdos619.exists_le_cliqueFree_ediam_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos619.exists_le_cliqueFree_ediam_le_two

/-- info: 'ErdosSwarm.Erdos619.add_edges_diam_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos619.add_edges_diam_three

/-- info: 'ErdosSwarm.Results.erdos_619_variants_add_edges_diam_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_619_variants_add_edges_diam_three
