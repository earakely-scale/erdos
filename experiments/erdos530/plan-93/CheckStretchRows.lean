import ErdosSwarm

/-!
# Checks for brief G3′ of the 93/100 plan (Erdős #530)

`stretch_rows` is restated verbatim from `Plan.lean` and proved in `StretchRows.lean`.
The examples check the window sum `737/1024` and the unit cost `1` of an inserted node.
They apply the right stretch at the `(768, 768)` shoulder `1152` with the image kept at
`s = 5`, and the left stretch at `384`, which moves the center. They also cover the three
cases of `img_choice`: near the left end, near the right end, and both images deep.
-/

open ErdosSwarm ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.Stretch
open ErdosSwarm.Erdos530Gap94.Stretch (ext stretch)

/-- G3′, verbatim from `Plan.lean`. -/
example (_hb : BaseRows) : AllRows := stretch_rows _hb

/-- The 383-point window of `broad` sums to `737/1024`, and `broad` vanishes from `192`. -/
example : ∑ t ∈ Finset.range 383, broad (Nat.dist 191 t) = 737 / 1024 := broad_window
example : broad 192 = 0 ∧ 0 < broad 191 :=
  ⟨broad_far le_rfl, by rw [broad_eq]; norm_num [tent]⟩

/-- An inserted unit sees `Tc = 737/1024` and a zero local row, so it costs exactly `1`. -/
example : (1 : ℝ) * (737 / 1024) + 1024 / 287 * (max 0 (1 - 0 / 2 - 737 / 1024)) ^ 2 = 1 :=
  G_unit

/-- Inserted nodes at distance at least `192` from the center have local row `0`. -/
example (s : ℕ) : localRow 1546 768 s ⟨1153, by norm_num⟩ = 0 := by
  rw [localRow_eq]
  exact lrow_far (by decide)

/-- The right stretch of the `(768, 768)` base by 10 units at its shoulder `1152`, keeping
the image center `5` (left case of `img_choice`). -/
example (c : Nodes 1536 → ℝ) (hs : Shoulder 768 1152 c) (hrow : RowOK 1536 768 5 c) :
    RowOK (1536 + 10) 768 5 (stretch 1152 10 c) :=
  rowOK_of_cost rfl (cost_stretch_right c (by norm_num) (by norm_num)
    (unitNear_of_shoulder hs (by norm_num) (by norm_num))
    (fun d _ _ => ⟨by omega, fun _ _ => by simp only [depthAt]; omega⟩)) hrow

/-- The left stretch at the shoulder `384` moves the center from `768` to `778`; the image
center `1540` of the stretched row reads the base row at `1530` (right case). -/
example (c : Nodes 1536 → ℝ) (hs : Shoulder 768 384 c) (hrow : RowOK 1536 768 1530 c) :
    RowOK (1536 + 10) (768 + 10) 1540 (stretch 384 10 c) :=
  rowOK_of_cost rfl (cost_stretch_left c (by norm_num) (by norm_num) (by norm_num)
    (unitNear_of_shoulder hs (by norm_num) (by norm_num))
    (fun d _ _ => ⟨by omega, fun _ _ => by simp only [depthAt]; omega⟩)) hrow

/-- Deep images: after a stretch by `5000`, the image center `3000` reads the base row at
`327`. -/
example : ImgOK 768 327 (768 + 5000) 3000 :=
  fun d _ _ => ⟨by omega, fun _ _ => by simp only [depthAt]; omega⟩

example (s' : ℕ) (hs : s' ≤ 768 + 5000) : ∃ s ≤ 768, ImgOK 768 s (768 + 5000) s' :=
  img_choice (by norm_num) hs

/--
info: 'ErdosSwarm.Erdos530Gap93.stretch_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms stretch_rows

/--
info: 'ErdosSwarm.Erdos530Gap93.Stretch.cost_stretch_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cost_stretch_right

/--
info: 'ErdosSwarm.Erdos530Gap93.Stretch.cost_stretch_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cost_stretch_left

/--
info: 'ErdosSwarm.Erdos530Gap93.Stretch.img_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms img_choice
