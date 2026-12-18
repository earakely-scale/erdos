import ErdosSwarm

/-!
# Checking the five-wheel certificate through the root import

The five-wheel `W₅` is the sharp example of
`experiments/erdos530/upper-marginal-sharp/terminal/TWO_LENGTHS.md`: hub `2`, rim
`0 – 1 – 4 – 5 – 3 – 0`. This file restates every theorem of `ErdosSwarm.Erdos530W5`,
pins the edge set, checks that the wheel inequality is tight and that the rim is a hole.
-/

namespace ErdosSwarm.Erdos530W5.Check

open ErdosSwarm.Erdos530S1 ErdosSwarm.Erdos530W5

example (u v : Fin 6) (h : w5.Adj u v) :
    ((u : ℤ) - v).natAbs ∈ ({1, 2, 3} : Finset ℕ) := w5_lengths u v h

example (u v : Fin 6) (h : w5.Adj u v) :
    (twoPairSite u + twoPairSite v = 7 ∨ twoPairSite u + twoPairSite v = 9) ∨
    ((twoPairSite u - twoPairSite v).natAbs = 1 ∨ (twoPairSite u - twoPairSite v).natAbs = 2) :=
  w5_twoPair u v h

example : twoPairSite = ![5, 4, 3, 2, 6, 1] := rfl

example : w5Point = fun _ => 1 / 3 := rfl

example (S : Finset (Fin 6)) (hS : w5.IsClique (S : Set (Fin 6))) :
    ∑ v ∈ S, w5Point v ≤ 1 := w5Point_clique S hS

example (S : Finset (Fin 6)) (hS : IsHole w5 S) (hodd : Odd S.card) :
    ∑ v ∈ S, w5Point v ≤ ((S.card : ℚ) - 1) / 2 := w5Point_oddHole S hS hodd

example (S : Finset (Fin 6)) (hS : w5.IsIndepSet (S : Set (Fin 6))) :
    ∑ v ∈ S, (if v = 2 then (2 : ℚ) else 1) ≤ 2 := w5_wheel S hS

example : w5Point ∉ convexHull ℚ
    ((fun S : Finset (Fin 6) => fun v => if v ∈ S then (1 : ℚ) else 0) ''
      {S | w5.IsIndepSet (S : Set (Fin 6))}) := w5Point_not_mem_stab

/-- The ten edges of `W₅`: the rim cycle `0 – 1 – 4 – 5 – 3 – 0` and five spokes at `2`. -/
private def edges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(1, 4), s(4, 5), s(5, 3), s(3, 0), s(2, 0), s(2, 1), s(2, 4), s(2, 5), s(2, 3)}

-- The edge set of `w5` is exactly the ten listed pairs.
example : ∀ u v : Fin 6, w5.Adj u v ↔ s(u, v) ∈ edges := by decide +kernel

example : edges.card = 10 := by decide

-- The wheel inequality is tight on the hub alone and on the rim pair `{0, 4}`.
example : w5.IsIndepSet (({2} : Finset (Fin 6)) : Set (Fin 6)) ∧
    ∑ v ∈ ({2} : Finset (Fin 6)), (if v = 2 then (2 : ℚ) else 1) = 2 := by decide +kernel

example : w5.IsIndepSet (({0, 4} : Finset (Fin 6)) : Set (Fin 6)) ∧
    ∑ v ∈ ({0, 4} : Finset (Fin 6)), (if v = 2 then (2 : ℚ) else 1) = 2 := by decide +kernel

-- The rim is an odd hole, and it is the hole on which the odd-hole bound is used.
example : IsHole w5 ({0, 1, 3, 4, 5} : Finset (Fin 6)) := by decide +kernel

-- Negative control: the whole wheel is not a hole, since the hub has five neighbours.
example : ¬ IsHole w5 Finset.univ := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530W5.w5_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w5_lengths

/-- info: 'ErdosSwarm.Erdos530W5.w5_twoPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w5_twoPair

/-- info: 'ErdosSwarm.Erdos530W5.w5Point_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w5Point_clique

/-- info: 'ErdosSwarm.Erdos530W5.w5Point_oddHole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w5Point_oddHole

/-- info: 'ErdosSwarm.Erdos530W5.w5_wheel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w5_wheel

/-- info: 'ErdosSwarm.Erdos530W5.w5Point_not_mem_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w5Point_not_mem_stab

end ErdosSwarm.Erdos530W5.Check
