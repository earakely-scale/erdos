import ErdosSwarm

/-!
Fixture for Erdős #508, `HadwigerNelsonAtMostSeven` (`χ(ℝ²) ≤ 7`, Isbell's bound).
Run: `lake env lean -DwarningAsError=true experiments/erdos508/at_most_seven/CheckAtMostSeven.lean`
-/

open SimpleGraph
open scoped Erdos508

/-- The Results export, by `type_of%` of the `_root_`-qualified FC name. -/
example : type_of% @_root_.Erdos508.HadwigerNelsonAtMostSeven :=
  ErdosSwarm.Results.erdos_508_hadwiger_nelson_at_most_seven

/-- FC 508.lean:107-108, token for token. -/
example : χ(ℝ²) ≤ 7 := ErdosSwarm.Erdos508.hadwigerNelson_le_seven

/-- The same statement with the notation unfolded. -/
example :
    (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber ≤ 7 :=
  ErdosSwarm.Erdos508.hadwigerNelson_le_seven

/-- With FC's `HadwigerNelsonAtLeastThree`, the chromatic number of the plane lies in `[3, 7]`. -/
example : 3 ≤ χ(ℝ²) ∧ χ(ℝ²) ≤ 7 :=
  ⟨Erdos508.HadwigerNelsonAtLeastThree, ErdosSwarm.Erdos508.hadwigerNelson_le_seven⟩

/-- The colouring is an explicit `ZMod 7`-colouring, so the graph is 7-colourable. -/
example : (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).Colorable 7 :=
  ErdosSwarm.Erdos508.colorable_seven

/-- The colouring is proper on every pair of points at distance one. -/
example (p q : EuclideanSpace ℝ (Fin 2)) (h : dist p q = 1) :
    ErdosSwarm.Erdos508.brickColor p ≠ ErdosSwarm.Erdos508.brickColor q :=
  ErdosSwarm.Erdos508.brickColor_ne_of_dist_eq_one h

/-- The arithmetic core, with its exact hypotheses. -/
example (A B : ℝ) (k dj : ℤ)
    (hA1 : 7 * (k : ℝ) + 49 / 20 * dj - 1 < A) (hA2 : A < 7 * (k : ℝ) + 49 / 20 * dj + 1)
    (hB1 : (dj : ℝ) - 1 < B) (hB2 : B < (dj : ℝ) + 1) : A ^ 2 + B ^ 2 ≠ 100 / 49 :=
  ErdosSwarm.Erdos508.brick_offset_ne A B k dj hA1 hA2 hB1 hB2

/-- Concrete values: the origin is in row 0, column 0; `(1, 0)` is in row 0, column 1
(`⌊10/7⌋ = 1`); `(0, 1)` is in row 1 (`⌊10/7⌋ = 1`) and column `⌊-49/20⌋ = -3`. -/
example : ErdosSwarm.Erdos508.row !₂[0, 0] = 0 ∧ ErdosSwarm.Erdos508.col !₂[0, 0] = 0 ∧
    ErdosSwarm.Erdos508.col !₂[1, 0] = 1 ∧ ErdosSwarm.Erdos508.row !₂[0, 1] = 1 ∧
    ErdosSwarm.Erdos508.col !₂[0, 1] = -3 := by
  simp only [ErdosSwarm.Erdos508.col, ErdosSwarm.Erdos508.row]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Int.floor_eq_iff]

#print axioms ErdosSwarm.Results.erdos_508_hadwiger_nelson_at_most_seven
#print axioms ErdosSwarm.Erdos508.hadwigerNelson_le_seven
#print axioms ErdosSwarm.Erdos508.brick_offset_ne
