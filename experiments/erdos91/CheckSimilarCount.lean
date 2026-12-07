import ErdosSwarm

/-!
Root-import checks for `ErdosSwarm.Erdos91.card_similar_subsets_le` (task t-b6368700f3).
Run after `lake build`: `lake env lean experiments/erdos91/CheckSimilarCount.lean`.
-/

open Erdos91 EuclideanGeometry

-- The exact displayed statement, with classical decidability.
open Classical in
example (A B : Finset ℝ²) (hA : 2 ≤ A.card) :
    (B.powerset.filter (fun C => Erdos91.DilationEquivSimilar A C)).card
      ≤ 2 * B.card * (B.card - 1) :=
  ErdosSwarm.Erdos91.card_similar_subsets_le A B hA

/-- The collinear three-point set `{(0,0), (1,0), (2,0)}`. -/
noncomputable def collinear3 : Finset ℝ² := {!₂[0, 0], !₂[1, 0], !₂[2, 0]}

lemma two_le_card_collinear3 : 2 ≤ collinear3.card := by
  refine Finset.one_lt_card.mpr ⟨!₂[0, 0], by simp [collinear3], !₂[1, 0], by simp [collinear3], ?_⟩
  intro h
  have := congrArg (fun p : ℝ² => p 0) h
  norm_num at this

-- The theorem applied to the collinear three-point `A`, for any finite `B`.
open Classical in
example (B : Finset ℝ²) :
    (B.powerset.filter (fun C => Erdos91.DilationEquivSimilar collinear3 C)).card
      ≤ 2 * B.card * (B.card - 1) :=
  ErdosSwarm.Erdos91.card_similar_subsets_le collinear3 B two_le_card_collinear3

-- ... and with `B = A`: at most 12 of its subsets are similar to it.
open Classical in
example : (collinear3.powerset.filter
    (fun C => Erdos91.DilationEquivSimilar collinear3 C)).card ≤ 12 := by
  have h := ErdosSwarm.Erdos91.card_similar_subsets_le collinear3 collinear3 two_le_card_collinear3
  have hc : collinear3.card = 3 := by
    rw [collinear3, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      have := congrArg (fun p : ℝ² => p 0) h
      norm_num at this
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h <;> have := congrArg (fun p : ℝ² => p 0) h <;> norm_num at this
  simpa [hc] using h

/-- The reflection `(x, y) ↦ (x, -y)` of the plane, an isometry. -/
noncomputable def mirror : ℝ² ≃ᵢ ℝ² where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.dist_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -x 1 - -y 1 = -(x 1 - y 1) by ring, abs_neg]

/-- A scalene triangle (sides `1`, `2`, `√5`). -/
noncomputable def scalene : Finset ℝ² := {!₂[0, 0], !₂[1, 0], !₂[0, 2]}

/-- Its mirror image in the `x`-axis. -/
noncomputable def scaleneMirror : Finset ℝ² := {!₂[0, 0], !₂[1, 0], !₂[0, -2]}

/-- A scalene triangle and its mirror image are `DilationEquivSimilar` (via a reflection), so
reflections must be counted in the bound. -/
theorem scalene_similar_mirror : Erdos91.DilationEquivSimilar scalene scaleneMirror := by
  refine ⟨mirror.toDilationEquiv, ?_⟩
  have e (x : ℝ²) : mirror.toDilationEquiv x = !₂[x 0, -x 1] := rfl
  simp only [scalene, scaleneMirror, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, e]
  norm_num

#print axioms ErdosSwarm.Erdos91.card_similar_subsets_le
#print axioms ErdosSwarm.Erdos91.eq_or_eq_lineReflection_of_isometry
#print axioms ErdosSwarm.Erdos91.image_eq_or_eq_of_agree
#print axioms scalene_similar_mirror
