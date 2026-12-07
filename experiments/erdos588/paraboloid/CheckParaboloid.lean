import ErdosSwarm

/-! Check the layered paraboloid bound for Euclidean grids and two finite sets of directions. -/

open ErdosSwarm.Erdos588

example {k d : ℕ} (hk : 2 ≤ k) {R : ℝ} {X V Z : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X.Finite) (hV : V.Finite) (hZ : Z.Finite) (hR : ∀ v ∈ V, ‖v‖ ^ 2 = R)
    (hXZ : ∀ x ∈ X, ∀ v ∈ V, ∀ i : ℕ, i < k → x + (i : ℝ) • v ∈ Z) :
    X.ncard * V.ncard ≤ _root_.Erdos588.numLinesWithPointsMax k (k * Z.ncard) :=
  ncard_mul_ncard_le_numLinesWithPointsMax hk hX hV hZ hR hXZ

/-- The three-term progressions from 0 and 1 in directions ±1 use six base points in all. -/
example : 4 ≤ _root_.Erdos588.numLinesWithPointsMax 3 18 := by
  let X : Set ℝ := {0, 1}
  let V : Set ℝ := {-1, 1}
  let Z : Set ℝ := {-2, -1, 0, 1, 2, 3}
  have hR : ∀ v ∈ V, ‖v‖ ^ 2 = (1 : ℝ) := by
    rintro v (rfl | rfl) <;> norm_num
  have hXZ : ∀ x ∈ X, ∀ v ∈ V, ∀ i : ℕ, i < 3 → x + (i : ℝ) • v ∈ Z := by
    rintro x (rfl | rfl) v (rfl | rfl) i hi <;> interval_cases i <;> norm_num [Z]
  have h := ncard_mul_ncard_le_numLinesWithPointsMax (by decide : 2 ≤ 3)
    (X := X) (V := V) (Z := Z) (by simp [X]) (by simp [V]) (by simp [Z]) hR hXZ
  norm_num [X, V, Z, Set.ncard_insert_of_notMem] at h
  exact h

/-- A zero direction still gives one line per starting point at the boundary k = 2. -/
example : 2 ≤ _root_.Erdos588.numLinesWithPointsMax 2 4 := by
  let X : Set ℝ := {0, 2}
  have h := ncard_mul_ncard_le_numLinesWithPointsMax (by decide : 2 ≤ 2)
    (X := X) (V := ({0} : Set ℝ)) (Z := X) (R := 0)
    (by simp [X]) (Set.finite_singleton _) (by simp [X])
    (by simp) (by rintro x hx v rfl i _; simpa using hx)
  norm_num [X, Set.ncard_insert_of_notMem] at h
  exact h

#print axioms ErdosSwarm.Erdos588.ncard_mul_ncard_le_numLinesWithPointsMax
