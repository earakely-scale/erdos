import ErdosSwarm

/-! Root-import checks for the two grid graphs and their independent-set bounds. -/

open ErdosSwarm.Erdos944

example {a b : ℕ} (u v : ZMod (4 * a * b + 1)) :
    (closeGraph a b).Adj u v ↔ u ≠ v ∧
      ∃ i ∈ ({-1, 0, 1} : Finset ℤ), ∃ j ∈ ({-1, 0, 1} : Finset ℤ),
        u - v = ((i + 2 * (a : ℤ) * j : ℤ) : ZMod (4 * a * b + 1)) :=
  closeGraph_adj_iff

example (a b : ℕ) : gridGraph a b = (closeGraph a b)ᶜ := gridGraph_eq_compl_closeGraph a b

example {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (u v : ZMod (4 * a * b + 1))
    (S : Finset (ZMod (4 * a * b + 1)))
    (hS : ((gridGraph a b).deleteEdges {s(u, v)}).IsIndepSet (S : Set (ZMod (4 * a * b + 1)))) :
    S.card ≤ 4 :=
  card_le_four_of_indep_deleteEdge ha hb s(u, v) S hS

example {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset (ZMod (4 * a * b + 1)))
    (hS : (gridGraph a b).IsIndepSet (S : Set (ZMod (4 * a * b + 1)))) : S.card ≤ 4 :=
  card_le_four_of_indep ha hb S hS

example {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (e : Sym2 (ZMod (4 * a * b + 1))) :
    ((gridGraph a b).deleteEdges {e}).indepNum ≤ 4 :=
  indepNum_deleteEdge_le_four ha hb e

example {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : (gridGraph a b).indepNum ≤ 4 :=
  indepNum_gridGraph_le_four ha hb

-- The four corners of a unit square attain the bound.
example : ∀ u ∈ ({0, 1, 4, 5} : Finset (ZMod 17)),
    ∀ v ∈ ({0, 1, 4, 5} : Finset (ZMod 17)), GridNear 2 2 u v := by decide

#print axioms closeGraph_adj_iff
#print axioms card_le_four_of_gridNear_centers
#print axioms card_le_four_of_indep_deleteEdge
#print axioms card_le_four_of_indep
#print axioms indepNum_deleteEdge_le_four
#print axioms indepNum_gridGraph_le_four
