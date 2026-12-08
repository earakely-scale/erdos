import ErdosSwarm

/-!
# Checks for the square-root lower bound in Erdős #1008

The one-edge graph has two isolated vertices. The complete graph on four vertices has six edges
and its spanning trees have three.
-/

open SimpleGraph ErdosSwarm.Erdos1008

example : type_of% @_root_.Erdos1008.erdos_1008.variants.lower_bound :=
  ErdosSwarm.Results.erdos_1008_variants_lower_bound

example : ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      c * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ) :=
  ErdosSwarm.Results.erdos_1008_variants_lower_bound

example {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ F ≤ G, F.IsAcyclic ∧ F.Reachable = G.Reachable ∧
      G.edgeSet.ncard ≤ F.edgeSet.ncard ^ 2 :=
  exists_spanning_forest_edge_bound G

example {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ F ≤ G, (cycleGraph 4).Free F ∧
      1 * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (F.edgeSet.ncard : ℝ) := by
  simpa only [one_mul, ← Real.sqrt_eq_rpow] using exists_free_cycleGraph_four_sqrt_le G

example : ∃ F ≤ (⊥ : SimpleGraph (Fin 0)), F.IsAcyclic ∧ F.edgeSet.ncard = 0 := by
  obtain ⟨F, hF, ha, _, _⟩ := exists_spanning_forest_edge_bound (⊥ : SimpleGraph (Fin 0))
  obtain rfl := le_bot_iff.mp hF
  exact ⟨⊥, le_rfl, ha, by simp⟩

example : ∃ F ≤ edge (0 : Fin 4) 1, F.IsAcyclic ∧ F.edgeSet.ncard = 1 := by
  obtain ⟨F, hF, ha, _, hsq⟩ := exists_spanning_forest_edge_bound (edge (0 : Fin 4) 1)
  have hone : (edge (0 : Fin 4) 1).edgeSet.ncard = 1 := by
    simp [edgeSet_edge_of_ne (by decide : (0 : Fin 4) ≠ 1)]
  have hup := Set.ncard_le_ncard (edgeSet_mono hF)
  rw [hone] at hup hsq
  refine ⟨F, hF, ha, ?_⟩
  have hpos : F.edgeSet.ncard ≠ 0 := by
    intro hz
    simp [hz] at hsq
  omega

example : ∃ F ≤ (⊤ : SimpleGraph (Fin 4)), F.IsTree ∧ F.edgeSet.ncard = 3 ∧
    6 ≤ F.edgeSet.ncard ^ 2 := by
  classical
  obtain ⟨F, hF, ha, hr, hsq⟩ := exists_spanning_forest_edge_bound (⊤ : SimpleGraph (Fin 4))
  have htree : F.IsTree := ⟨⟨fun v w => hr ▸ preconnected_top v w⟩, ha⟩
  have hcard := (isTree_iff_connected_and_card.mp htree).2
  change F.edgeSet.ncard + 1 = Nat.card (Fin 4) at hcard
  have hsix : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    decide
  rw [hsix] at hsq
  exact ⟨F, hF, htree, by simpa using hcard, hsq⟩

#print axioms ErdosSwarm.Erdos1008.exists_spanning_forest_edge_bound
#print axioms ErdosSwarm.Erdos1008.exists_free_cycleGraph_four_sqrt_le
#print axioms ErdosSwarm.Results.erdos_1008_variants_lower_bound
