import ErdosSwarm

/-!
# Checking the `M1` certificate through the root import

`M1` (graph6 `ELpw`) is the minimal non-h-perfect graph of
`experiments/erdos530/upper-marginal-sharp/terminal/REALIZE.md` realized with one sum and
two differences. This file restates every theorem of `ErdosSwarm.Erdos530M1`, pins the
edge set, and checks the tight 5-hole `{0, 3, 2, 1, 4}` and the tight triangle `{1, 2, 5}`.
-/

namespace ErdosSwarm.Erdos530M1.Check

open ErdosSwarm.Erdos530S1 ErdosSwarm.Erdos530M1

example (u v : Fin 6) (h : m1.Adj u v) :
    oneSumSite u + oneSumSite v = 7 ∨
    (oneSumSite u - oneSumSite v).natAbs ∈ ({1, 2} : Finset ℕ) := m1_oneSum u v h

example : oneSumSite = ![6, 5, 3, 1, 4, 2] := rfl

example : m1Point = ![2 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 3] := rfl

example (S : Finset (Fin 6)) (hS : m1.IsClique (S : Set (Fin 6))) :
    ∑ v ∈ S, m1Point v ≤ 1 := m1Point_clique S hS

example (S : Finset (Fin 6)) (hS : IsHole m1 S) (hodd : Odd S.card) :
    ∑ v ∈ S, m1Point v ≤ ((S.card : ℚ) - 1) / 2 := m1Point_oddHole S hS hodd

example (S : Finset (Fin 6)) (hS : m1.IsIndepSet (S : Set (Fin 6))) : S.card ≤ 2 :=
  m1_alpha S hS

example : m1Point ∉ convexHull ℚ
    ((fun S : Finset (Fin 6) => fun v => if v ∈ S then (1 : ℚ) else 0) ''
      {S | m1.IsIndepSet (S : Set (Fin 6))}) := m1Point_not_mem_stab

/-- The nine edges of `M1` as listed in REALIZE.md. -/
private def edges : Finset (Sym2 (Fin 6)) :=
  {s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(1, 5), s(2, 3), s(2, 5), s(3, 5), s(4, 5)}

-- The edge set of `m1` is exactly the nine listed pairs.
example : ∀ u v : Fin 6, m1.Adj u v ↔ s(u, v) ∈ edges := by decide +kernel

example : edges.card = 9 := by decide

-- The 5-cycle `0 – 3 – 2 – 1 – 4 – 0` is a hole, and `m1Point` is tight on it.
example : IsHole m1 ({0, 3, 2, 1, 4} : Finset (Fin 6)) := by decide +kernel

example : ∑ v ∈ ({0, 3, 2, 1, 4} : Finset (Fin 6)), m1Point v = 2 := by decide +kernel

-- The triangle `{1, 2, 5}` is a clique, and `m1Point` is tight on it.
example : m1.IsClique (({1, 2, 5} : Finset (Fin 6)) : Set (Fin 6)) := by decide +kernel

example : ∑ v ∈ ({1, 2, 5} : Finset (Fin 6)), m1Point v = 1 := by decide +kernel

-- The total mass is `7/3`, above `α(M1) = 2`, and `{0, 1}` attains `α`.
example : ∑ v, m1Point v = 7 / 3 := by decide +kernel

example : m1.IsIndepSet (({0, 1} : Finset (Fin 6)) : Set (Fin 6)) := by decide +kernel

-- Negative control: the whole vertex set is not a hole.
example : ¬ IsHole m1 Finset.univ := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530M1.m1_oneSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m1_oneSum

/-- info: 'ErdosSwarm.Erdos530M1.m1Point_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m1Point_clique

/-- info: 'ErdosSwarm.Erdos530M1.m1Point_oddHole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m1Point_oddHole

/-- info: 'ErdosSwarm.Erdos530M1.m1_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m1_alpha

/-- info: 'ErdosSwarm.Erdos530M1.m1Point_not_mem_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m1Point_not_mem_stab

end ErdosSwarm.Erdos530M1.Check
