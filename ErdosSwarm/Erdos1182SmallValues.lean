import ErdosSwarm.Erdos1182Chvatal

/-!
# Erdős #1182 on two and three vertices

The five-cycle and its complement both avoid triangles, so the triangle fails to be 3-good.
Chvátal's theorem supplies a 3-good tree with one edge on two vertices and one with two
edges on three vertices. The triangle is the only graph on three vertices with more edges.
These observations give the first two entries of each table in `variants.small_values`.
-/

namespace ErdosSwarm.Erdos1182.SmallValues

open SimpleGraph

/-- The five-cycle witnesses the failure of the Ramsey property for two triangles on five vertices. -/
theorem not_isTriangleGood_top : ¬ _root_.Erdos1182.IsTriangleGood (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  change graphRamsey (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) = 5 at h
  have hRamsey : ∀ C : SimpleGraph (Fin 5),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ (⊤ : SimpleGraph (Fin 3)).IsContained Cᶜ := by
    rw [← h]
    exact Nat.sInf_mem (graphRamsey_set_nonempty _)
  rcases hRamsey (cycleGraph 5) with hcycle | hcompl
  · exact hcycle.not_cliqueFree (cliqueFinset_eq_empty_iff.mp (by decide))
  · exact hcompl.not_cliqueFree (cliqueFinset_eq_empty_iff.mp (by decide))

private theorem top_edge_count (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

private theorem edge_count_le_choose {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n.choose 2 := by
  rw [← top_edge_count]
  exact Set.ncard_le_ncard (edgeSet_mono le_top)

/-- On two vertices the cap in the definition of `F` is one edge. -/
theorem F_two : _root_.Erdos1182.F 2 = 1 := by
  refine le_antisymm ?_ (F_ge_pred (n := 2) le_rfl)
  exact csSup_le' fun q hq => hq.1

/-- Allowing three edges on three vertices would require the triangle to be 3-good. -/
theorem F_three : _root_.Erdos1182.F 3 = 2 := by
  refine le_antisymm ?_ (F_ge_pred (n := 3) (by decide))
  apply csSup_le'
  intro q hq
  by_contra! h
  apply not_isTriangleGood_top
  apply hq.2 _ connected_top
  rw [top_edge_count]
  exact h

-- A star on n + 1 vertices gives the lower bound in both values of f.
private theorem star_le_f (n : ℕ) : n ≤ _root_.Erdos1182.f (n + 1) := by
  let T := starGraph (0 : Fin (n + 1))
  have hT : T.IsTree := isTree_starGraph _
  have hcard := (isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  refine le_csSup ⟨(n + 1).choose 2, ?_⟩ ⟨T, hT.connected, by omega, chvatal T hT⟩
  rintro q ⟨G, _, rfl, _⟩
  exact edge_count_le_choose G

/-- A single edge attains the maximum on two vertices. -/
theorem f_two : _root_.Erdos1182.f 2 = 1 := by
  refine le_antisymm ?_ (star_le_f 1)
  apply csSup_le'
  rintro q ⟨G, _, rfl, _⟩
  exact edge_count_le_choose G

/-- A two-edge tree attains the maximum on three vertices. -/
theorem f_three : _root_.Erdos1182.f 3 = 2 := by
  refine le_antisymm ?_ (star_le_f 2)
  apply csSup_le'
  rintro q ⟨G, _, rfl, hgood⟩
  by_contra! h
  have htop : G = ⊤ := edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top) (by
    rw [top_edge_count]
    exact h))
  exact not_isTriangleGood_top (htop ▸ hgood)

end ErdosSwarm.Erdos1182.SmallValues
