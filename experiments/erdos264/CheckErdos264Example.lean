import ErdosSwarm

/-!
# Fixture for Erdős #264 `variants.example`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks:
* `y 0 = 2`, `y 1 = 4`, `y 2 = 16`, `y 3 = 256`, with `y 3 = y 2 ^ 2`;
* the general theorem applied to `X n = 2^(2^n) - 1` (`b n = -1`, `B = 1`), so
  `1 + 1/3 + 1/15 + 1/255 + ⋯` is irrational;
* the final contradiction at `Y = 16`, `B = 1`: `(16 + β)(15 + β) ≠ 256 + γ - 1` for
  `β, γ ∈ {-1, 0, 1}`. For example, `β = 0` gives `240` and `β = 1` gives `272`, while the
  right side is `254`, `255` or `256`.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos264.erdos_264.variants.example :=
  ErdosSwarm.Results.erdos_264_variants_example

-- The literal FC statement (FC 264.lean:68, `namespace Erdos264`, `open Filter`,
-- `open scoped ENNReal Asymptotics`).

namespace Erdos264

open Filter

open scoped ENNReal Asymptotics

example : IsIrrationalitySequence (fun n ↦ 2 ^ (2 ^ n)) :=
  ErdosSwarm.Erdos264Example.variants_example

example : IsIrrationalitySequence (fun n ↦ 2 ^ (2 ^ n)) :=
  ErdosSwarm.Results.erdos_264_variants_example

end Erdos264

namespace Erdos264ExampleFixture

open ErdosSwarm.Erdos264Example

example : y 0 = 2 ∧ y 1 = 4 ∧ y 2 = 16 ∧ y 3 = 256 := by
  unfold y; norm_num

example : y 3 = y 2 ^ 2 := y_succ 2

/-- `∑ 1 / (2^(2^n) - 1)` is irrational. -/
example : Irrational (∑' n, (1 : ℝ) / ((2 : ℤ) ^ (2 ^ n) - 1 : ℤ)) := by
  refine irrational_of_bounded (fun n => (2 : ℤ) ^ (2 ^ n) - 1) 1 (fun n => ?_) (fun n => ?_)
  · norm_num
  · have h : (2 : ℤ) ≤ 2 ^ (2 ^ n) := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
    omega

/-- The final contradiction at `Y = 16`, `B = 1`. -/
example : ∀ β γ : ℤ, |β| ≤ 1 → |γ| ≤ 1 → (16 + β) * (16 + β - 1) ≠ 16 ^ 2 + γ - 1 :=
  fun β γ hβ hγ => sq_sub_ne 16 β γ 1 (by exact_mod_cast hβ) (by exact_mod_cast hγ) (by norm_num)

example : (16 + 0) * (16 + 0 - 1) = (240 : ℤ) ∧ (16 + 1) * (16 + 1 - 1) = (272 : ℤ) := by
  norm_num

end Erdos264ExampleFixture

/-- info: 'ErdosSwarm.Erdos264Example.irrational_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos264Example.irrational_of_bounded

/-- info: 'ErdosSwarm.Erdos264Example.variants_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos264Example.variants_example

/-- info: 'ErdosSwarm.Results.erdos_264_variants_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_264_variants_example
