import ErdosSwarm

/-!
Root-only fixture for Erdős #834 `parts.i` (`ErdosSwarm/Erdos834Transversal.lean`).

* The FC statement (FC 834.lean:44-49), restated verbatim and proved from the module and from
  `Results`.
* Sharpness of `degree_le_six`: the complete `3`-graph `K` on `Fin 5` (10 edges) has transversal
  number `3`, deleting any edge `e` leaves the `2`-transversal `univ \ e`, and every vertex has
  degree exactly `6`.
-/

open Finset

theorem check_parts_i :
    ¬ ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ (H : Set (Finset (Fin n))).HasFiniteTransversal 3 ∧
      ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal 2 ∧
      (∀ e ∈ H, (H.erase e : Set (Finset (Fin n))).HasFiniteTransversal 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v :=
  ErdosSwarm.Erdos834.parts_i

theorem check_parts_i_results : type_of% @Erdos834.erdos_834.parts.i :=
  ErdosSwarm.Results.erdos_834_parts_i

example : type_of% @Erdos834.erdos_834.parts.i := check_parts_i

/-- The complete `3`-uniform hypergraph on five points. -/
def K : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powersetCard 3

theorem K_uniform : K.IsUniform 3 := fun _ he => (mem_powersetCard.mp he).2

theorem K_card : K.card = 10 := by decide

theorem K_tau3 : (K : Set (Finset (Fin 5))).HasFiniteTransversal 3 :=
  ⟨{0, 1, 2}, by decide, by simp only [mem_coe]; decide⟩

theorem K_not_tau2 : ¬ (K : Set (Finset (Fin 5))).HasFiniteTransversal 2 := by
  simp only [Set.HasFiniteTransversal, mem_coe]
  decide

theorem K_critical : ∀ e ∈ K, (K.erase e : Set (Finset (Fin 5))).HasFiniteTransversal 2 := by
  intro e he
  refine ⟨univ \ e, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ e), (mem_powersetCard.mp he).2, card_univ,
      Fintype.card_fin]
  · intro g hg
    rw [mem_coe, mem_erase] at hg
    have hg3 := (mem_powersetCard.mp hg.2).2
    have he3 := (mem_powersetCard.mp he).2
    by_contra! h
    apply hg.1
    refine eq_of_subset_of_card_le (fun v hv => ?_) (by omega)
    by_contra hve
    exact h v (mem_sdiff.mpr ⟨mem_univ v, hve⟩) hv

theorem K_degree : ∀ v : Fin 5, K.hypergraphDegree v = 6 := by decide

/-- `degree_le_six` is sharp: `K` meets all its hypotheses and every degree equals `6`. -/
example : ∀ v : Fin 5, K.hypergraphDegree v ≤ 6 :=
  ErdosSwarm.Erdos834.degree_le_six K_uniform K_not_tau2 K_critical

example : ∃ H : Finset (Finset (Fin 5)), H.IsUniform 3 ∧
    (H : Set (Finset (Fin 5))).HasFiniteTransversal 3 ∧
    ¬ (H : Set (Finset (Fin 5))).HasFiniteTransversal 2 ∧
    (∀ e ∈ H, (H.erase e : Set (Finset (Fin 5))).HasFiniteTransversal 2) ∧
    ∀ v : Fin 5, 6 ≤ H.hypergraphDegree v :=
  ⟨K, K_uniform, K_tau3, K_not_tau2, K_critical, fun v => (K_degree v).ge⟩

/--
info: 'ErdosSwarm.Erdos834.parts_i' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos834.parts_i

/--
info: 'ErdosSwarm.Results.erdos_834_parts_i' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_834_parts_i

/--
info: 'ErdosSwarm.Erdos834.degree_le_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos834.degree_le_six
