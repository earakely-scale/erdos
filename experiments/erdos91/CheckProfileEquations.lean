import ErdosSwarm

/-!
# Fixed-parameter checks for the three-distance profiles

The regular hexagon with its center has squared distances 1, 3 and 4. For two
adjacent vertices as the unit-leg endpoints, the other four vertices have indices
1, 3, 5 and 7. Four colors also certify that these parameters allow at most four
simultaneous profiles.
-/

open ErdosSwarm.Erdos91.ThreeDistance

example : decode (3 : ℤ) 4 5 = (1, 3, 4) := rfl

private lemma cast_vertex_wheel (i : Fin 27) :
    ((vertex 3 4 1 i : ℤ) : ℝ) = vertex (3 : ℝ) 4 1 i := by
  simpa [Int.coe_castRingHom] using map_vertex (Int.castRingHom ℝ) (3 : ℤ) 4 1 i

private lemma cast_edge_wheel (i j : Fin 27) :
    ((edge 3 4 1 i j : ℤ) : ℝ) = edge (3 : ℝ) 4 1 i j := by
  simpa [Int.coe_castRingHom] using map_edge (Int.castRingHom ℝ) (3 : ℤ) 4 1 i j

private lemma wheel_equations_iff (S : Finset (Fin 27)) :
    Equations (3 : ℝ) 4 1 S ↔ Equations (3 : ℤ) 4 1 S := by
  simp only [Equations, ← cast_vertex_wheel, ← cast_edge_wheel, Int.cast_eq_zero]

private theorem wheel_four : Equations (3 : ℝ) 4 1 {1, 3, 5, 7} := by
  apply (wheel_equations_iff _).mpr
  unfold Equations
  decide

example : Equations (3 : ℝ) 4 1 {3, 7} :=
  Equations.mono (show ({3, 7} : Finset (Fin 27)) ⊆ {1, 3, 5, 7} by decide) wheel_four

-- Choosing vertices two steps apart on the hexagon gives squared base 3.
example : Equations (3 : ℤ) 4 3 {0, 2, 4, 6} := by
  unfold Equations
  decide

example : vertex (3 : ℝ) 4 1 0 = -8 := by
  rw [← cast_vertex_wheel, show vertex (3 : ℤ) 4 1 0 = -8 by decide]
  norm_num

-- Among profiles satisfying the vertex equation, each color class has incompatible pairs.
private def wheelColor (i : Fin 27) : Fin 4 :=
  if i = 1 ∨ i = 15 then 0
  else if i = 3 ∨ i = 19 then 1
  else if i = 5 ∨ i = 9 then 2
  else 3

private lemma different_colors : ∀ i j : Fin 27, vertex (3 : ℤ) 4 1 i = 0 →
    vertex (3 : ℤ) 4 1 j = 0 → i ≠ j → edge (3 : ℤ) 4 1 i j = 0 → wheelColor i ≠ wheelColor j := by
  decide

private theorem wheel_card_le_four {S : Finset (Fin 27)} (h : Equations (3 : ℝ) 4 1 S) :
    S.card ≤ 4 := by
  have hz := (wheel_equations_iff S).mp h
  have hinj : Set.InjOn wheelColor S := by
    intro i hi j hj hc
    by_contra hij
    exact different_colors i j (hz.1 i hi) (hz.1 j hj) hij (hz.2 i hi j hj hij) hc
  have hcard := Finset.card_le_univ (S.image wheelColor)
  rwa [Finset.card_image_of_injOn hinj, Fintype.card_fin] at hcard

#print axioms ErdosSwarm.Erdos91.ThreeDistance.Equations.mono
#print axioms ErdosSwarm.Erdos91.ThreeDistance.map_vertex
#print axioms ErdosSwarm.Erdos91.ThreeDistance.map_edge
#print axioms wheel_four
#print axioms wheel_card_le_four
