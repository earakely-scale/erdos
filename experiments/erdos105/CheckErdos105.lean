import ErdosSwarm

/-! # Checking Erdős Problem 105, `variants.hickerson` (`|A| = |B| + 2` fails) -/

open EuclideanGeometry ErdosSwarm.Erdos105

/-- The FC statement (FC 105.lean:59-61, under FC's `open EuclideanGeometry` at line 35),
restated token for token, proved by the module theorem. -/
example : ¬ ∀ A B : Finset ℝ², Disjoint A B →
    A.card = B.card + 2 → ¬ Collinear ℝ (A : Set ℝ²) →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] :=
  ErdosSwarm.Erdos105.hickerson

/-- The same literal statement, proved by the Results export. -/
example : ¬ ∀ A B : Finset ℝ², Disjoint A B →
    A.card = B.card + 2 → ¬ Collinear ℝ (A : Set ℝ²) →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] :=
  ErdosSwarm.Results.erdos_105_variants_hickerson

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos105.erdos_105.variants.hickerson := hickerson
example : type_of% @_root_.Erdos105.erdos_105.variants.hickerson :=
  ErdosSwarm.Results.erdos_105_variants_hickerson

/- ## The witness -/

example : A2 = {(30, 30), (60, 60), (0, 0), (12, 84), (15, 105), (0, 180)} := rfl
example : B2 = {(20, 80), (20, 20), (20, 140), (0, 120)} := rfl
example : A2.card = 6 ∧ B2.card = 4 ∧ Disjoint A2 B2 := by decide +kernel

/-- Sample incidences: `(0,0)–(30,30)` through `(20,20)`, `(0,0)–(0,180)` through `(0,120)`,
`(12,84)–(15,105)` through `(20,140)`, `(30,30)–(12,84)` through `(0,120)`. -/
example : cross (0, 0) (30, 30) (20, 20) = 0 ∧ cross (0, 0) (0, 180) (0, 120) = 0 ∧
    cross (12, 84) (15, 105) (20, 140) = 0 ∧ cross (30, 30) (12, 84) (0, 120) = 0 := by decide

/-- The non-collinear triple used, and a pair that `(20,20)` does not cover. -/
example : cross (0, 0) (30, 30) (12, 84) = 2160 := by decide
example : cross (12, 84) (15, 105) (20, 20) ≠ 0 := by decide

/-- `cross` detects collinearity in both directions on a sample. -/
example : pt (2, 2) ∈ line[ℝ, pt (0, 0), pt (1, 1)] :=
  mem_line_of_cross (by decide) (by decide)
example : pt (1, 2) ∉ line[ℝ, pt (0, 0), pt (1, 1)] := fun h => by
  have := cross_eq_zero_of_mem_line h
  revert this; decide

/-- Dropping a point of `B` breaks the covering: without `(0,120)`, the line
`(0,0)–(0,180)` misses `B`. -/
example : ¬ ∀ p ∈ A2, ∀ q ∈ A2, p ≠ q →
    ∃ r ∈ ({(20, 80), (20, 20), (20, 140)} : Finset (ℤ × ℤ)), cross p q r = 0 := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos105.hickerson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.hickerson
/-- info: 'ErdosSwarm.Results.erdos_105_variants_hickerson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_105_variants_hickerson
/-- info: 'ErdosSwarm.Erdos105.not_forall_of_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.not_forall_of_config
/-- info: 'ErdosSwarm.Erdos105.mem_line_of_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.mem_line_of_cross
/-- info: 'ErdosSwarm.Erdos105.cross_eq_zero_of_mem_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.cross_eq_zero_of_mem_line
/-- info: 'ErdosSwarm.Erdos105.A2_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.A2_cover
