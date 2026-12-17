import ErdosSwarm

/-!
# Checking the S1 certificate through the root import

The offsets are the first-stage realization in `terminal/REACH.md`.
The cycle and disjoint-triangles examples test connectivity in the definition of a hole.
-/

namespace ErdosSwarm.Erdos530S1.Check

example : ∑ v, s1Point v = 7 / 2 := s1Point_sum

example (S : Finset (Fin 9)) (hS : s1.IsClique (S : Set (Fin 9))) :
    ∑ v ∈ S, s1Point v ≤ 1 := s1Point_clique S hS

example (S : Finset (Fin 9)) (hS : IsHole s1 S) (hodd : Odd S.card) :
    ∑ v ∈ S, s1Point v ≤ ((S.card : ℚ) - 1) / 2 := s1Point_oddHole S hS hodd

example (S : Finset (Fin 9)) (hS : s1.IsIndepSet (S : Set (Fin 9))) :
    S.card ≤ 3 := s1_indep_card_le S hS

example : s1Point ∉ convexHull ℚ
    ((fun S : Finset (Fin 9) => fun v => if v ∈ S then (1 : ℚ) else 0) ''
      {S | s1.IsIndepSet (S : Set (Fin 9))}) := s1Point_not_mem_stab

example (v : Fin 9) : 0 ≤ s1Point v := s1Point_nonneg v

example : ∃ S : Finset (Fin 9), s1.IsIndepSet (S : Set (Fin 9)) ∧ S.card = 3 :=
  s1_exists_indep_card_three

-- Choosing one vertex from each fibre gives an odd hole with equality in its bound.
example : ∃ S : Finset (Fin 9), IsHole s1 S ∧ S.card = 7 ∧ ∑ v ∈ S, s1Point v = 3 :=
  ⟨{0, 1, 6, 4, 8, 2, 7}, by decide +kernel⟩

/-- Integer sites in the vertex order of S1. -/
private def offset : Fin 9 → ℤ := ![25, 21, 1, 5, 11, 13, 17, 3, 9]

example : ∀ i j : Fin 9, s1.Adj i j ↔ i ≠ j ∧
    (|offset i - offset j| = 2 ∨ |offset i - offset j| = 4 ∨
      offset i + offset j = 10 ∨ offset i + offset j = 28) := by decide +kernel

example : IsHole (SimpleGraph.cycleGraph 5) Finset.univ := by decide +kernel

/-- Vertices 0, 1, 2 form one triangle and vertices 3, 4, 5 form the other. -/
private def twoTriangles : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val / 3 = v.val / 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Comparing the triangle labels decides adjacency. -/
private instance : DecidableRel twoTriangles.Adj := fun _ _ => by
  unfold twoTriangles
  infer_instance

example : ∀ v, (Finset.univ.filter (twoTriangles.Adj v)).card = 2 := by decide +kernel

example : ¬ IsHole twoTriangles Finset.univ := by decide +kernel

/-- info: 'ErdosSwarm.Erdos530S1.s1Point_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s1Point_clique

/-- info: 'ErdosSwarm.Erdos530S1.s1Point_oddHole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s1Point_oddHole

/-- info: 'ErdosSwarm.Erdos530S1.s1Point_not_mem_stab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms s1Point_not_mem_stab

end ErdosSwarm.Erdos530S1.Check
