import ErdosSwarm

/-! Root-import checks for the odd-parameter circulants in Erdős #944. -/

open Erdos944 SimpleGraph ErdosSwarm.Erdos944

universe u

example {m : ℕ} (x y : ZMod (4 * m + 1)) :
    (Odd.graph m).Adj x y ↔ ¬ ∃ d ∈ ({-11, -9, -8, -7, -5, -3, -1, 0, 1, 3, 5, 7, 8, 9, 11} : Finset ℤ),
      y - x = (d : ZMod (4 * m + 1)) := not_congr Odd.near_iff

example {m : ℕ} (hm : 7 ≤ m) (ho : Odd m) :
    (Odd.graph m).IsErdos944 (m + 1) 1 := Odd.graph_isErdos944 hm ho

example (m : ℕ) (hm : 7 ≤ m) (hodd : Odd m) :
    ∃ (V : Type u) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G (m + 1) 1 :=
  Odd.exists_isErdos944 hm hodd

example (m : ℕ) (hm : 7 ≤ m) (hodd : Odd m) :
    ∃ (V : Type 0) (G : SimpleGraph V), Erdos944.SimpleGraph.IsErdos944 G (m + 1) 1 :=
  Odd.exists_isErdos944.{0} hm hodd

example {m : ℕ} (hm : m = 7 ∨ 9 ≤ m)
    (e : Sym2 (ZMod (4 * m + 1))) (S : Finset (ZMod (4 * m + 1)))
    (hS : ((Odd.graph m).deleteEdges {e}).IsIndepSet (S : Set _)) :
    S.card ≤ 4 := Odd.card_le_four_of_indep_deleteEdge hm e S hS

example {m : ℕ} (ho : Odd m) (v : ZMod (4 * m + 1)) :
    ((Odd.graph m).induce {v}ᶜ).Colorable m := Odd.puncture_colorable ho v

example : (Odd.graph 7).IsErdos944 8 1 := Odd.graph_isErdos944 (by decide) (by decide)
example : (Odd.graph 9).IsErdos944 10 1 := Odd.graph_isErdos944 (by decide) (by decide)
example : (Odd.graph 11).IsErdos944 12 1 := Odd.graph_isErdos944 (by decide) (by decide)
example : (Odd.graph 13).IsErdos944 14 1 := Odd.graph_isErdos944 (by decide) (by decide)

-- The accepted composite case and the odd family leave only six for k ≥ 5.
example (k : ℕ) (hk : 5 ≤ k) (h6 : k ≠ 6) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k 1 := by
  by_cases hp : (k - 1).Prime
  · have ho := hp.odd_of_ne_two (by omega)
    have hm : 7 ≤ k - 1 := by have := Nat.odd_iff.mp ho; omega
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using Odd.exists_isErdos944.{u} hm ho
  · exact dirac_conjecture_k_sub_one_not_prime k (by omega) hp

#print axioms ErdosSwarm.Erdos944.Odd.card_le_four_of_indep_deleteEdge
#print axioms ErdosSwarm.Erdos944.Odd.puncture_colorable
#print axioms ErdosSwarm.Erdos944.Odd.graph_isErdos944
#print axioms ErdosSwarm.Erdos944.Odd.exists_isErdos944
