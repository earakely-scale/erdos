import ErdosSwarm

/-!
# Checks for Pósa's theorem in Erdős #767

The Results entry has the FC type, written out below. The upper bound holds for any finite vertex
type with at least four vertices. Instances: `g 1 4 = 4`, `g 1 5 = 6`, `g 1 10 = 16`; `K_{2,2}`
(the 4-cycle) has `4` edges and no chord; `K₄` (6 edges, more than `2 · 4 - 4`) has a cycle with a
chord; `K_{2,3}` has `6` edges.
-/

open Finset SimpleGraph Erdos767 ErdosSwarm.Erdos767

example : type_of% @_root_.Erdos767.erdos_767.variants.posa :=
  ErdosSwarm.Results.erdos_767_variants_posa

example (n : ℕ) (hn : 4 ≤ n) : g 1 n = 2 * n - 4 :=
  ErdosSwarm.Results.erdos_767_variants_posa n hn

-- the upper bound for any finite vertex type
example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ¬ HasCycleWithIncidentChords G 1) (hV : 4 ≤ Fintype.card V) :
    #G.edgeFinset + 4 ≤ 2 * Fintype.card V :=
  card_edgeFinset_add_four_le hG hV

-- the base case: four vertices span at most four edges
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ¬ HasCycleWithIncidentChords G 1) {s : Finset V} (hs : #s = 4) :
    #(edgesIn (G := G) s) ≤ 4 :=
  card_edgesIn_le_four hG hs

-- instances
example : g 1 4 = 4 := posa 4 le_rfl
example : g 1 5 = 6 := posa 5 (by norm_num)
example : g 1 10 = 16 := posa 10 (by norm_num)

-- `K_{2,2}` is the 4-cycle: 4 edges, no chord
example : #(posaGraph 4).edgeFinset = 4 := card_edgeFinset_posaGraph (by norm_num)
example : ¬ HasCycleWithIncidentChords (posaGraph 4) 1 :=
  posaGraph_not_hasCycleWithIncidentChords 4

-- `K_{2,3}` has 6 edges
example : #(posaGraph 5).edgeFinset = 6 := card_edgeFinset_posaGraph (by norm_num)

-- `K₄` has `6 > 2 · 4 - 4` edges, so it has a cycle with a chord
example : HasCycleWithIncidentChords (⊤ : SimpleGraph (Fin 4)) 1 := by
  classical
  by_contra h
  have hb := card_edgeFinset_add_four_le h (by simp)
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hb
  revert hb
  decide

/--
info: 'ErdosSwarm.Erdos767.posa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos767.posa

/--
info: 'ErdosSwarm.Results.erdos_767_variants_posa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_767_variants_posa

/--
info: 'ErdosSwarm.Erdos767.card_edgeFinset_add_four_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos767.card_edgeFinset_add_four_le

/--
info: 'ErdosSwarm.Erdos767.posaGraph_not_hasCycleWithIncidentChords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos767.posaGraph_not_hasCycleWithIncidentChords
