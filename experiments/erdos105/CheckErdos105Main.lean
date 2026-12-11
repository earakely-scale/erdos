import ErdosSwarm

/-! # Checking Erdős Problem 105, `erdos_105` (`|A| = |B| + 3` fails) -/

open EuclideanGeometry ErdosSwarm.Erdos105

/-- The FC statement (FC 105.lean:49-52, under FC's `open EuclideanGeometry` at line 35),
restated token for token, proved by the module theorem. -/
example :
    ¬ ∀ A B : Finset ℝ², Disjoint A B → A.card = B.card + 3 →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] :=
  ErdosSwarm.Erdos105.erdos_105

/-- The same literal statement, proved by the Results export. -/
example :
    ¬ ∀ A B : Finset ℝ², Disjoint A B → A.card = B.card + 3 →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] :=
  ErdosSwarm.Results.erdos_105

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos105.erdos_105 := ErdosSwarm.Erdos105.erdos_105
example : type_of% @_root_.Erdos105.erdos_105 := ErdosSwarm.Results.erdos_105

/- ## The witness -/

example : A3 = {(210, 210), (210, 630), (210, 1050), (315, 315), (315, 420), (315, 525),
    (350, 70), (350, 210), (350, 350)} := rfl
example : B3 = {(315, 210), (294, 462), (350, 490), (210, 1470), (420, 0), (330, 330)} := rfl
example : A3.card = 9 ∧ B3.card = 6 ∧ Disjoint A3 B3 := by decide +kernel

/-- The rows `y = 3` and `y = 5` of the projective picture meet at the horizontal point at
infinity, whose image is `(420, 0)`. The pair `(1,1)–(5,3)` passes through `(3,2)`. -/
example : cross (210, 630) (350, 210) (420, 0) = 0 ∧ cross (210, 1050) (315, 525) (420, 0) = 0 ∧
    cross (210, 210) (350, 210) (315, 210) = 0 := by decide

/-- The non-collinear triple used by `erdos_105`. -/
example : cross (210, 210) (210, 630) (315, 315) = -44100 := by decide

/-- Every point of `B3` is needed: dropping any one leaves a pair of `A3` uncovered. -/
example : ∀ b ∈ B3, ¬ ∀ p ∈ A3, ∀ q ∈ A3, p ≠ q → ∃ r ∈ B3.erase b, cross p q r = 0 := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos105.erdos_105' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.erdos_105
/-- info: 'ErdosSwarm.Results.erdos_105' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_105
/-- info: 'ErdosSwarm.Erdos105.A3_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos105.A3_cover
