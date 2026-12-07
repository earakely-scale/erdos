import ErdosSwarm

/-! Root-import checks for the edge-count bound and its application to the 37-vertex witness. -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.EdgeCountCheck

universe u

theorem lt_ncard_edgeSet_of_isErdos944 {V : Type u} {G : SimpleGraph V} {k r : ℕ}
    (h : G.IsErdos944 k r) (hk : 2 ≤ k) : r < G.edgeSet.ncard :=
  ErdosSwarm.Erdos944.lt_ncard_edgeSet_of_isErdos944 h hk

theorem edgeSet_finite_of_isErdos944 {V : Type u} {G : SimpleGraph V} {k r : ℕ}
    (h : G.IsErdos944 k r) (hk : 2 ≤ k) : G.edgeSet.Finite :=
  ErdosSwarm.Erdos944.edgeSet_finite_of_isErdos944 h hk

example : 2 < (LargeK.squareGraph 3 2 2).edgeSet.ncard :=
  lt_ncard_edgeSet_of_isErdos944
    (LargeK.isErdos944_of_hyp944 LargeK.squareGraph_three_two_two_hyp944) (by decide)

end ErdosSwarm.Erdos944.EdgeCountCheck

#print axioms ErdosSwarm.Erdos944.lt_ncard_edgeSet_of_isErdos944
#print axioms ErdosSwarm.Erdos944.edgeSet_finite_of_isErdos944
