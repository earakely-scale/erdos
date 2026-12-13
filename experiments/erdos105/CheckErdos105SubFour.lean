import ErdosSwarm

/-! # Checking Erdős Problem 105, `variants.sub_four` (`|A| = |B| + 4` fails) -/

open EuclideanGeometry ErdosSwarm.Erdos105

/-- The FC statement (FC 105.lean:86-89, under FC's `open EuclideanGeometry` at line 35),
restated token for token, proved by the module theorem. -/
example :
    ¬ ∀ A B : Finset ℝ², Disjoint A B → A.card = B.card + 4 →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] :=
  ErdosSwarm.Erdos105.sub_four

/-- The same literal statement, proved by the Results export. -/
example :
    ¬ ∀ A B : Finset ℝ², Disjoint A B → A.card = B.card + 4 →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] :=
  ErdosSwarm.Results.erdos_105_variants_sub_four

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos105.erdos_105.variants.sub_four := ErdosSwarm.Erdos105.sub_four
example : type_of% @_root_.Erdos105.erdos_105.variants.sub_four :=
  ErdosSwarm.Results.erdos_105_variants_sub_four

/- ## The witness -/

example : A4 = {(840, 735), (910, 770), (1050, 840), (630, 630), (840, 840), (840, 420),
    (840, 672), (1260, 1260), (700, 560), (780, 660)} := rfl
example : B4 = {(770, 700), (840, 700), (924, 840), (980, 700), (735, 525), (0, 0)} := rfl
example : A4.card = 10 ∧ B4.card = 6 ∧ Disjoint A4 B4 := by decide +kernel

/-- The images of the four directions in `A` lie on one line (the image of the line at
infinity), and so does `(770, 700)`, the image of the direction `(1,2)` in `B`. -/
example : cross (840, 735) (910, 770) (1050, 840) = 0 ∧ cross (840, 735) (910, 770) (630, 630) = 0 ∧
    cross (840, 735) (910, 770) (770, 700) = 0 := by decide

/-- The non-collinear triple used by `sub_four`. -/
example : cross (840, 735) (910, 770) (840, 840) = 7350 := by decide

/-- Every point of `B4` is needed: dropping any one leaves a pair of `A4` uncovered. -/
example : ∀ b ∈ B4, ¬ ∀ p ∈ A4, ∀ q ∈ A4, p ≠ q → ∃ r ∈ B4.erase b, cross p q r = 0 := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos105.sub_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.sub_four
/--
info: 'ErdosSwarm.Results.erdos_105_variants_sub_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_105_variants_sub_four
/-- info: 'ErdosSwarm.Erdos105.A4_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.A4_cover
