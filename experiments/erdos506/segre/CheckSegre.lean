import ErdosSwarm

/-!
# Check: Erdős #506, `erdos_506.variants.segre_n_eq_eight`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos506/segre/CheckSegre.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos506.erdos_506.variants.segre_n_eq_eight :=
  ErdosSwarm.Results.erdos_506_variants_segre_n_eq_eight

-- The same statement, written out token for token as in FC 506.lean:110-113.
section Literal

open EuclideanGeometry Erdos506

example :
    ∃ P : Finset ℝ²,
      P.card = 8 ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
      numCircles (P : Set ℝ²) < (8 - 1).choose 2 :=
  ErdosSwarm.Results.erdos_506_variants_segre_n_eq_eight

end Literal

section Witness

open EuclideanGeometry

-- The witness: 8 points, not collinear, not concyclic, at most 19 < 21 circles.
example : ErdosSwarm.Erdos506.P.card = 8 := ErdosSwarm.Erdos506.card_P
example : ¬ Collinear ℝ (ErdosSwarm.Erdos506.P : Set ℝ²) := ErdosSwarm.Erdos506.not_collinear_P
example : ¬ Cospherical (ErdosSwarm.Erdos506.P : Set ℝ²) :=
  ErdosSwarm.Erdos506.not_cospherical_P
example : Erdos506.numCircles (ErdosSwarm.Erdos506.P : Set ℝ²) ≤ 19 :=
  ErdosSwarm.Erdos506.numCircles_P
example : (8 - 1).choose 2 = 21 := by decide

-- The 7 circle points lie on the unit circle; `(3/5, 4/5)` and `(4/5, 3/5)` are rational points.
example : ∀ i, ErdosSwarm.Erdos506.px i ^ 2 + ErdosSwarm.Erdos506.py i ^ 2 = 1 :=
  ErdosSwarm.Erdos506.px_sq_add_py_sq
example : (3 / 5 : ℚ) ^ 2 + (4 / 5) ^ 2 = 1 := by norm_num

-- The three antipodal pairs, which no circle through the origin can contain.
example : ErdosSwarm.Erdos506.pt 0 + ErdosSwarm.Erdos506.pt 1 = 0 :=
  ErdosSwarm.Erdos506.pt_add_pt_01
example : ErdosSwarm.Erdos506.pt 2 + ErdosSwarm.Erdos506.pt 3 = 0 :=
  ErdosSwarm.Erdos506.pt_add_pt_23
example : ErdosSwarm.Erdos506.pt 4 + ErdosSwarm.Erdos506.pt 5 = 0 :=
  ErdosSwarm.Erdos506.pt_add_pt_45

-- 21 pairs minus 3 antipodal pairs, plus the unit circle: 19 targets.
example : ErdosSwarm.Erdos506.targets.card = 19 := ErdosSwarm.Erdos506.card_targets
example : (7 : ℕ).choose 2 - 3 + 1 = 19 := by decide

end Witness

/--
info: 'ErdosSwarm.Results.erdos_506_variants_segre_n_eq_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_506_variants_segre_n_eq_eight

/--
info: 'ErdosSwarm.Erdos506.numCircles_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos506.numCircles_P
