import ErdosSwarm

/-! Root-import checks for monotonicity and the five-chromatic square graph. -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.MonoCheck

universe u

theorem isErdos944_mono {V : Type u} {G : SimpleGraph V} {k r r' : ℕ}
    (h : G.IsErdos944 k r) (hr : r' ≤ r) : G.IsErdos944 k r' :=
  ErdosSwarm.Erdos944.isErdos944_mono h hr

theorem exists_isErdos944_of_le {k r r' : ℕ} (hr : r' ≤ r)
    (h : ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r' :=
  ErdosSwarm.Erdos944.exists_isErdos944_of_le hr h

example : (LargeK.squareGraph 3 2 2).IsErdos944 5 1 :=
  isErdos944_mono (LargeK.isErdos944_of_hyp944 LargeK.squareGraph_three_two_two_hyp944) (by decide)

end ErdosSwarm.Erdos944.MonoCheck

#print axioms ErdosSwarm.Erdos944.isErdos944_mono
#print axioms ErdosSwarm.Erdos944.exists_isErdos944_of_le
