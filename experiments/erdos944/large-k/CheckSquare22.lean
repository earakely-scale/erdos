import ErdosSwarm

/-! Root-import checks for the 37-vertex square graph `squareGraph 3 2 2` (Erdős #944, k = 5,
r = 2). Lean-checked: every 10-set of sites spans at least three edges by a kernel-checked search. -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.LargeK

/-- The task statement, restated token for token. -/
theorem squareGraph_three_two_two_hyp944_check :
    Hyp944 (squareGraph 3 2 2) (3 ^ 2) (2 * 2) (3 - 1) :=
  squareGraph_three_two_two_hyp944

example : (squareGraph 3 2 2).IsErdos944 5 2 :=
  isErdos944_of_hyp944 squareGraph_three_two_two_hyp944

example : ∃ (V : Type 2) (G : SimpleGraph V), G.IsErdos944 5 2 :=
  ⟨ULift.{2} (SquareSite 3 2 2), _,
    isErdos944_of_hyp944 (squareGraph_three_two_two_hyp944.comap Equiv.ulift)⟩

end ErdosSwarm.Erdos944.LargeK

#print axioms ErdosSwarm.Erdos944.LargeK.squareGraph_three_two_two_hyp944
#print axioms ErdosSwarm.Erdos944.LargeK.Sq22.edges_ge
