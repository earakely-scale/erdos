import ErdosSwarm

/-! # Checking the hexagonal lower bound `π / (8√3) ≤ m₁` for Erdős Problem 232

FC `erdos_232.variants.hexagonal_lower_bound` (232.lean:108) is restated verbatim below. The set is
the union of the open discs of radius `1 / 2` about the hexagonal lattice `(2a + b, √3 b)`. -/

open MeasureTheory Metric

namespace Erdos232

/-- FC's statement, token for token, inside FC's namespace. -/
example : Real.pi / (8 * Real.sqrt 3) ≤ m₁ :=
  ErdosSwarm.Results.erdos_232_variants_hexagonal_lower_bound

end Erdos232

/-- With the accepted triangle bound: `π / (8√3) ≤ m₁ ≤ 1/3`. -/
example : Real.pi / (8 * Real.sqrt 3) ≤ Erdos232.m₁ ∧ Erdos232.m₁ ≤ 1 / 3 :=
  ⟨ErdosSwarm.Erdos232.Hexagonal.hexagonal_lower_bound, ErdosSwarm.Erdos232.m₁_le_third⟩

/-- The witness set is open (hence measurable) and avoids unit distances. -/
example : IsOpen ErdosSwarm.Erdos232.Hexagonal.hexSet ∧
    Erdos214.UnitDistanceAvoiding ErdosSwarm.Erdos232.Hexagonal.hexSet :=
  ⟨ErdosSwarm.Erdos232.Hexagonal.isOpen_hexSet,
    ErdosSwarm.Erdos232.Hexagonal.unitDistanceAvoiding_hexSet⟩

/-- Its upper density is at least `π / (8√3)`. -/
example : Real.pi / (8 * Real.sqrt 3) ≤
    Erdos232.upperDensity ErdosSwarm.Erdos232.Hexagonal.hexSet :=
  ErdosSwarm.Erdos232.Hexagonal.le_upperDensity_hexSet

/-- The set is nonempty: it contains the origin, the centre of the disc at `(0, 0)`. -/
example : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ErdosSwarm.Erdos232.Hexagonal.hexSet := by
  have h0 : ErdosSwarm.Erdos232.Hexagonal.cen (0, 0) = 0 := by
    ext i; fin_cases i <;> simp [ErdosSwarm.Erdos232.Hexagonal.cen]
  exact Set.mem_iUnion.2 ⟨(0, 0), h0 ▸ mem_ball_self (by norm_num)⟩

/-- `π / (8√3) ≈ 0.2267` exceeds `1/5`, a numerical sanity check on the constant. -/
example : (1 : ℝ) / 5 < Real.pi / (8 * Real.sqrt 3) := by
  have hs : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [Real.pi_gt_three]

/--
info: 'ErdosSwarm.Results.erdos_232_variants_hexagonal_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_232_variants_hexagonal_lower_bound

/--
info: 'ErdosSwarm.Erdos232.Hexagonal.le_upperDensity_hexSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos232.Hexagonal.le_upperDensity_hexSet
