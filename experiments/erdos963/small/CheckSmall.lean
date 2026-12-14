import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos963Small`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos963/small/CheckSmall.lean`

FC `963.lean`, line 106 (`erdos_963.parts.ii`) and lines 190–192 (`erdos_963.variants.positive`),
restated token for token, then with `n < 16` resp. `A.card < 16` added. The restated bodies are
checked against `type_of%` by `rfl`, and the axioms are pinned.
-/

namespace Erdos963

example : (type_of% Erdos963.erdos_963.parts.ii) =
    ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ f n := rfl

example : (type_of% Erdos963.erdos_963.variants.positive) =
    ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) →
      ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) := rfl

example : ∀ n : ℕ, 1 ≤ n → n < 16 → Nat.log 2 n ≤ f n :=
  ErdosSwarm.Erdos963.parts_ii_lt_16

example : ∀ A : Finset ℝ, (∀ a ∈ A, 0 < a) → A.card < 16 →
    ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) :=
  ErdosSwarm.Erdos963.positive_lt_16

-- Instances: `f 8 ≥ 3` and `f 15 ≥ 3`.
example : 3 ≤ f 8 := by
  have := ErdosSwarm.Erdos963.parts_ii_lt_16 8 (by norm_num) (by norm_num)
  have h : Nat.log 2 8 = 3 := by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num
  rwa [h] at this

example : 3 ≤ f 15 := by
  have := ErdosSwarm.Erdos963.parts_ii_lt_16 15 (by norm_num) (by norm_num)
  have h : Nat.log 2 15 = 3 := by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num
  rwa [h] at this

-- The triple lemma on `{1, 2, 4}` (`1 + 2 ≠ 4`).
example : AddDissociated ({1, 2, 4} : Set ℝ) :=
  ErdosSwarm.Erdos963.dissociated_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- info: 'ErdosSwarm.Erdos963.parts_ii_lt_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos963.parts_ii_lt_16

/-- info: 'ErdosSwarm.Erdos963.positive_lt_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos963.positive_lt_16

/-- info: 'ErdosSwarm.Erdos963.positive_succ_lt_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos963.positive_succ_lt_8

end Erdos963
