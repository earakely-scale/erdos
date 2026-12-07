import ErdosSwarm

/-! Root-import checks for the general edge-connectivity bound and its sharpness on `G17`. -/

open SimpleGraph
open ErdosSwarm.Erdos944

universe u

example {V : Type u} (G : SimpleGraph V) {m r : ℕ} (hm : 1 ≤ m)
    (h : _root_.Erdos944.SimpleGraph.IsErdos944 G (m + 1) r) :
    G.IsEdgeConnected (m * (r + 1)) :=
  isEdgeConnected_of_isErdos944 G hm h

example : G17.{0}.IsEdgeConnected 8 ∧ ¬ G17.{0}.IsEdgeConnected 9 := G17_edgeConnectivity

example {V : Type 2} (G : SimpleGraph V) (h : _root_.Erdos944.SimpleGraph.IsErdos944 G 4 2)
    (F : Set (Sym2 V)) (hF : F.ncard < 9) (u v : V) : (G.deleteEdges F).Reachable u v := by
  have : Finite V := finite_of_isErdos944 h (by decide)
  apply isEdgeConnected_of_isErdos944 G (m := 3) (r := 2) (by decide) h u v
  rw [← Set.coe_ncard_eq_encard]
  exact_mod_cast hF

#print axioms ErdosSwarm.Erdos944.isEdgeConnected_of_isErdos944
#print axioms ErdosSwarm.Erdos944.G17_edgeConnectivity
