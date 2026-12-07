import ErdosSwarm

/-! Root-import checks for Kitamura's 48-vertex graph. -/

universe u

open ErdosSwarm.Erdos944

example : type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_eq_four.{u} :=
  dirac_four.{u}

example : ∃ (V : Type) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G 4 1 :=
  dirac_four.{0}

example : ∃ (V : Type 3) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G 4 1 :=
  dirac_four.{3}

example : Fintype.card K4.Vertex = 48 := by
  simp [K4.Vertex, Fintype.card_perm, Nat.factorial]

example : ∀ i : Fin 6, K4.label (K4.generator i) = (![1, 2, 7, 14, 24, 40] : Fin 6 → Fin 48) i :=
  by decide +kernel

example : K4.graph.{u}.chromaticNumber = 4 := K4.chromatic_number

example : K4.graph.{u}.Colorable 4 :=
  colorable_succ_of_induce_compl _ (.up 1) (K4.delete_vertex_colorable _)

example (v : ULift.{u} K4.Vertex) : (K4.graph.induce {v}ᶜ).Colorable 3 :=
  K4.delete_vertex_colorable v

example (e : Sym2 (ULift.{u} K4.Vertex)) : ¬ (K4.graph.deleteEdges {e}).Colorable 3 :=
  K4.delete_edge_not_three_colorable e

#print axioms ErdosSwarm.Erdos944.K4.chromatic_number
#print axioms ErdosSwarm.Erdos944.K4.delete_vertex_colorable
#print axioms ErdosSwarm.Erdos944.K4.delete_edge_not_three_colorable
#print axioms ErdosSwarm.Erdos944.dirac_four
