import ErdosSwarm

/-!
Fixture for Erdős #508, `HadwigerNelsonAtLeast4` (`4 ≤ χ(ℝ²)`, the Moser spindle).
Run: `lake env lean -DwarningAsError=true experiments/erdos508/at_least_four/CheckAtLeastFour.lean`
-/

open SimpleGraph
open scoped Erdos508

/-- The Results export, by `type_of%` of the `_root_`-qualified FC name. -/
example : type_of% @_root_.Erdos508.HadwigerNelsonAtLeast4 :=
  ErdosSwarm.Results.erdos_508_hadwiger_nelson_at_least_4

/-- FC 508.lean `HadwigerNelsonAtLeast4`, token for token. -/
example : 4 ≤ χ(ℝ²) := ErdosSwarm.Erdos508.hadwigerNelson_ge_four

/-- The same statement with the notation unfolded. -/
example :
    4 ≤ (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber :=
  ErdosSwarm.Erdos508.hadwigerNelson_ge_four

/-- From the two Results exports, the chromatic number of the plane lies in `[4, 7]`. -/
example : 4 ≤ χ(ℝ²) ∧ χ(ℝ²) ≤ 7 :=
  ⟨ErdosSwarm.Results.erdos_508_hadwiger_nelson_at_least_4,
    ErdosSwarm.Results.erdos_508_hadwiger_nelson_at_most_seven⟩

/-- The plane's unit distance graph is not 3-colourable. -/
example : ¬ (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).Colorable 3 :=
  ErdosSwarm.Erdos508.not_colorable_three

/-- The finite core: every map from the seven spindle vertices to three colours is constant on
one of the eleven listed unit-distance pairs. -/
example : ∀ f : Fin 7 → Fin 3, ∃ i j : Fin 7,
    ErdosSwarm.Erdos232.Spindle.E i j = true ∧ f i = f j :=
  ErdosSwarm.Erdos508.spindle_not_three_colorable

/-- info: 'ErdosSwarm.Results.erdos_508_hadwiger_nelson_at_least_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_508_hadwiger_nelson_at_least_4

/-- info: 'ErdosSwarm.Erdos508.hadwigerNelson_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos508.hadwigerNelson_ge_four
