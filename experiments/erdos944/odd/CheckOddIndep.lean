import ErdosSwarm

/-! Independence in the Erdős #944 circulant, including the wrap modulo 33. -/

open ErdosSwarm.Erdos944

example (m : ℕ) (u v : OddSite m) : Decidable (OddNear m u v) := inferInstance

example (m : ℕ) (u v : OddSite m) : (oddGraph m).Adj u v ↔ ¬ OddNear m u v := Iff.rfl

example {m : ℕ} (hm : 7 ≤ m) (e : Sym2 (OddSite m)) (S : Finset (OddSite m))
    (hS : ((oddGraph m).deleteEdges {e}).IsIndepSet (S : Set (OddSite m))) :
    S.card ≤ 4 := odd_card_le_four_of_indep_deleteEdge hm e S hS

example {m : ℕ} (hm : 7 ≤ m) (S : Finset (OddSite m))
    (hS : (oddGraph m).IsIndepSet (S : Set (OddSite m))) :
    S.card ≤ 4 := odd_card_le_four_of_indep hm S hS

example {m : ℕ} (hm : 7 ≤ m) (e : Sym2 (OddSite m)) :
    ((oddGraph m).deleteEdges {e}).indepNum ≤ 4 := odd_indepNum_deleteEdge_le_four hm e

example {m : ℕ} (hm : 7 ≤ m) : (oddGraph m).indepNum ≤ 4 := indepNum_oddGraph_le_four hm

example (e : Sym2 (OddSite 7)) (S : Finset (OddSite 7))
    (hS : ((oddGraph 7).deleteEdges {e}).IsIndepSet S) : S.card ≤ 4 :=
  odd_card_le_four_of_indep_deleteEdge (by decide) e S hS

example (e : Sym2 (OddSite 11)) (S : Finset (OddSite 11))
    (hS : ((oddGraph 11).deleteEdges {e}).IsIndepSet S) : S.card ≤ 4 :=
  odd_card_le_four_of_indep_deleteEdge (by decide) e S hS

-- The displacements 11 and −11 from zero are themselves close modulo 33.
example : OddNear 8 11 (-11) := by decide

-- The four vertices 0, 1, 8, 9 attain the bound after every single deletion.
example (e : Sym2 (OddSite 8)) : ((oddGraph 8).deleteEdges {e}).indepNum = 4 := by
  let S : Finset (OddSite 8) := {0, 1, 8, 9}
  have hS : (oddGraph 8).IsNIndepSet 4 S := by decide
  have hind : ((oddGraph 8).deleteEdges {e}).IsIndepSet S := by
    intro u hu v hv huv hadj
    exact hS.isIndepSet hu hv huv (SimpleGraph.deleteEdges_adj.mp hadj).1
  exact le_antisymm (odd_indepNum_deleteEdge_le_four (by decide) e)
    (hS.card_eq ▸ hind.card_le_indepNum)

-- At the preceding parameter, deleting {0, 2} leaves these five independent vertices.
example : ((oddGraph 6).deleteEdges {s(0, 2)}).IsNIndepSet 5 {0, 1, 2, 9, 18} := by decide

#print axioms ErdosSwarm.Erdos944.odd_card_le_four_of_indep_deleteEdge
#print axioms ErdosSwarm.Erdos944.odd_card_le_four_of_indep
#print axioms ErdosSwarm.Erdos944.odd_indepNum_deleteEdge_le_four
#print axioms ErdosSwarm.Erdos944.indepNum_oddGraph_le_four
