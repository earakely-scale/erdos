import ErdosSwarm

/-!
# Checking the `N2` certificate through the root import

`N2` (graph6 `HHUKb\u`) is the minimal non-h-perfect 9-vertex graph of
`experiments/erdos530/upper-marginal-sharp/terminal/REALIZE9.md` realized with two sums and
two differences. This file restates every theorem of `ErdosSwarm.Erdos530N2`, pins the edge
set, checks that the realization is an edge subset and not induced, and checks the masses.
-/

namespace ErdosSwarm.Erdos530N2.Check

open ErdosSwarm.Erdos530S1 ErdosSwarm.Erdos530N2

example (u v : Fin 9) (h : n2.Adj u v) :
    twoPairSite u + twoPairSite v ∈ ({18, 14} : Finset ℤ) ∨
    (twoPairSite u - twoPairSite v).natAbs ∈ ({2, 6} : Finset ℕ) := n2_twoPairs u v h

example : twoPairSite = ![17, 11, 5, 9, 7, 1, 15, 13, 3] := rfl

example : n2Point = ![2 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3] := rfl

example (S : Finset (Fin 9)) (hS : n2.IsClique (S : Set (Fin 9))) :
    ∑ v ∈ S, n2Point v ≤ 1 := n2Point_clique S hS

example (S : Finset (Fin 9)) (hS : ErdosSwarm.Erdos530S1.IsHole n2 S) (hodd : Odd S.card) :
    ∑ v ∈ S, n2Point v ≤ ((S.card : ℚ) - 1) / 2 := n2Point_oddHole S hS hodd

example (S : Finset (Fin 9)) (hS : n2.IsIndepSet (S : Set (Fin 9))) : S.card ≤ 3 :=
  n2_alpha S hS

example : n2Point ∉ convexHull ℚ
    ((fun S : Finset (Fin 9) => fun v => if v ∈ S then (1 : ℚ) else 0) ''
      {S | n2.IsIndepSet (S : Set (Fin 9))}) := n2Point_not_mem_stab

/-- The eighteen edges of `N2` as listed in REALIZE9.md. -/
private def edges : Finset (Sym2 (Fin 9)) :=
  {s(0, 5), s(0, 6), s(1, 2), s(1, 4), s(1, 7), s(1, 8), s(2, 3), s(2, 7), s(2, 8),
    s(3, 4), s(3, 6), s(3, 8), s(4, 5), s(4, 7), s(5, 7), s(5, 8), s(6, 7), s(6, 8)}

-- The edge set of `n2` is exactly the eighteen listed pairs.
example : ∀ u v : Fin 9, n2.Adj u v ↔ s(u, v) ∈ edges := by decide

example : edges.card = 18 := by decide

/-- The label relation of the two recorded pairs at the sites `twoPairSite`. -/
private abbrev labelled (u v : Fin 9) : Prop :=
  twoPairSite u + twoPairSite v ∈ ({18, 14} : Finset ℤ) ∨
    (twoPairSite u - twoPairSite v).natAbs ∈ ({2, 6} : Finset ℕ)

-- The non-edges `01`, `13`, `24` are in the label relation, so the realization is an edge
-- subset and not induced.
example : ¬ n2.Adj 0 1 ∧ labelled 0 1 := by decide
example : ¬ n2.Adj 1 3 ∧ labelled 1 3 := by decide
example : ¬ n2.Adj 2 4 ∧ labelled 2 4 := by decide

-- They are the only labelled non-edges among distinct vertices.
example : ∀ u v : Fin 9, u ≠ v → labelled u v → ¬ n2.Adj u v →
    s(u, v) ∈ ({s(0, 1), s(1, 3), s(2, 4)} : Finset (Sym2 (Fin 9))) := by decide

-- `{0, 1, 3}` is independent, so `α(N2) = 3` is attained.
example : n2.IsIndepSet (({0, 1, 3} : Finset (Fin 9)) : Set (Fin 9)) := by decide

-- The total mass is `10/3`, above `α(N2) = 3`.
example : ∑ v, n2Point v = 10 / 3 := by decide +kernel

-- Negative control: the whole vertex set is not a hole.
example : ¬ IsHole n2 Finset.univ := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530N2.n2_twoPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms n2_twoPairs

/-- info: 'ErdosSwarm.Erdos530N2.n2Point_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms n2Point_clique

/-- info: 'ErdosSwarm.Erdos530N2.n2Point_oddHole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms n2Point_oddHole

/-- info: 'ErdosSwarm.Erdos530N2.n2_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms n2_alpha

/-- info: 'ErdosSwarm.Erdos530N2.n2Point_not_mem_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms n2Point_not_mem_stab

end ErdosSwarm.Erdos530N2.Check
