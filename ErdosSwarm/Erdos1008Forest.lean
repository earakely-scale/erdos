import FormalConjectures.ErdosProblems.«1008»

/-!
# The square-root lower bound for Erdős #1008

Erdős, *Some unsolved problems in graph theory and combinatorial analysis* (1971),
records the square-root bound, as noted in Formal Conjectures, problem 1008.
We prove it with constant one by counting degrees in a spanning forest.
-/

open SimpleGraph

namespace ErdosSwarm.Erdos1008

/-- The component of `v` in `F` contains `v` and all its neighbours in `G`. -/
private theorem degree_le_edges_of_reachable_eq {V : Type*} [Fintype V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hreach : F.Reachable = G.Reachable) (v : V) :
    G.degree v ≤ F.edgeFinset.card := by
  classical
  let C := F.connectedComponentMk v
  have hsub : insert v (G.neighborFinset v) ⊆ C.supp.toFinset := by
    apply Finset.insert_subset
    · exact Set.mem_toFinset.mpr rfl
    · intro w hw
      apply Set.mem_toFinset.mpr
      change F.connectedComponentMk w = F.connectedComponentMk v
      apply ConnectedComponent.sound
      rw [hreach]
      exact ((G.mem_neighborFinset v w).mp hw).symm.reachable
  have hverts : G.degree v + 1 ≤ Nat.card C := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
      ← Set.ncard_eq_toFinset_card'] at hcard
    exact hcard
  have hcomp := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hedge : Nat.card C.toSimpleGraph.edgeSet ≤ Nat.card F.edgeSet :=
    Nat.card_le_card_of_injective _ (Embedding.induce C.supp).mapEdgeSet.injective
  rw [F.edgeFinset_card, ← Nat.card_eq_fintype_card]
  omega

/-- Every finite graph with `m` edges has a spanning forest with `t` edges such that `m ≤ t²`. -/
theorem exists_spanning_forest_edge_bound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ F ≤ G, F.IsAcyclic ∧ F.Reachable = G.Reachable ∧
      G.edgeSet.ncard ≤ F.edgeSet.ncard ^ 2 := by
  classical
  obtain ⟨F, hFG, hacyc, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  refine ⟨F, hFG, hacyc, hreach, ?_⟩
  -- Each nonisolated vertex of G contributes at least one to the degree sum of F.
  have hdegree (v : V) : G.degree v ≤ F.edgeFinset.card * F.degree v := by
    by_cases hz : G.degree v = 0
    · simp [hz]
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero hz)
    have hpath : F.Reachable v w := hreach ▸ hvw.reachable
    obtain ⟨p⟩ := hpath
    have hpos := (p.adj_snd (p.not_nil_of_ne hvw.ne)).degree_pos_left
    exact (degree_le_edges_of_reachable_eq G F hreach v).trans (Nat.le_mul_of_pos_right _ hpos)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hdegree v)
  rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges,
    F.sum_degrees_eq_twice_card_edges] at hsum
  rw [← G.coe_edgeFinset, ← F.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  nlinarith only [hsum]

/-- Every finite graph contains a four-cycle-free subgraph with at least `√m` edges. -/
theorem exists_free_cycleGraph_four_sqrt_le {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ F ≤ G, (cycleGraph 4).Free F ∧ Real.sqrt G.edgeSet.ncard ≤ F.edgeSet.ncard := by
  obtain ⟨F, hFG, hacyc, _, hsq⟩ := exists_spanning_forest_edge_bound G
  refine ⟨F, hFG, isAcyclic_iff_free_cycleGraph.mp hacyc 4 (by decide), ?_⟩
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hsq⟩

end ErdosSwarm.Erdos1008
