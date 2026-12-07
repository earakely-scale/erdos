import ErdosSwarm

/-! Root-import checks for the explicit six-chromatic witness for Erdős #944. -/

universe u

open ErdosSwarm.Erdos944

example : ∃ (V : Type u) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G 6 1 :=
  dirac_six.{u}

example : ∃ (V : Type) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G 6 1 :=
  dirac_six.{0}

example : ∃ (V : Type 2) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G 6 1 :=
  dirac_six.{2}

-- Check the public graph against its five undirected cyclic distances.
example : ∀ a b : Fin 21, K6.graph.{0}.Adj (.up a) (.up b) ↔
    min (Nat.dist a.val b.val) (21 - Nat.dist a.val b.val) ∈ ([1, 3, 4, 5, 6] : List ℕ) := by
  unfold K6.graph
  decide +kernel

example : K6.graph.{u}.chromaticNumber = 6 := K6.chromatic_number
example : K6.graph.{u}.IsCritical 6 := K6.isCritical
example (e : Sym2 (ULift.{u} (Fin 21))) : ¬ K6.graph.IsCriticalEdge e :=
  K6.no_critical_edge e

#print axioms ErdosSwarm.Erdos944.K6.chromatic_number
#print axioms ErdosSwarm.Erdos944.K6.isCritical
#print axioms ErdosSwarm.Erdos944.K6.no_critical_edge
#print axioms ErdosSwarm.Erdos944.dirac_six
