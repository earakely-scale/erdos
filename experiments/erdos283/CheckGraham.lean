import ErdosSwarm

/-! # Checking Erdős Problem 283, Graham's theorem (`Condition X`) -/

open Filter Polynomial Finset

namespace Erdos283

/-- The FC statement, restated token for token, proved by the module theorem. -/
example : Condition X := ErdosSwarm.Erdos283.graham

/-- The same statement, proved by the Results export. -/
example : Condition X := ErdosSwarm.Results.erdos_283_variants_graham

/-- The body of `Condition` at `p = X`, copied from the FC definition. -/
example :
    (∀ n : ℤ, ∃ z : ℤ, (X : ℚ[X]).eval (n : ℚ) = z) → (X : ℚ[X]).leadingCoeff > 0 →
    ¬ (∃ d : ℤ, d ≥ 2 ∧ ∀ n : ℤ, n ≥ 1 → ∃ z : ℤ, (X : ℚ[X]).eval (n : ℚ) = d * z) →
    ∀ᶠ (m : ℤ) in atTop, ∃ k ≥ 1, ∃ n : Fin (k + 1) → ℤ, 0 = n 0 ∧ StrictMono n ∧
    1 = ∑ i ∈ Finset.Icc 1 (Fin.last k), (1 : ℚ) / (n i) ∧
    (m : ℚ) = ∑ i ∈ Finset.Icc 1 (Fin.last k), (X : ℚ[X]).eval (n i : ℚ) :=
  ErdosSwarm.Erdos283.graham

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos283.erdos_283.variants.graham := ErdosSwarm.Erdos283.graham
example : type_of% @_root_.Erdos283.erdos_283.variants.graham :=
  ErdosSwarm.Results.erdos_283_variants_graham

end Erdos283

open ErdosSwarm.Erdos283

/-- `78 = 3 + 4 + 8 + 9 + 12 + 18 + 24` with reciprocals summing to `1`. -/
example : (3 + 4 + 8 + 9 + 12 + 18 + 24 : ℕ) = 78 := by norm_num
example : (1 / 3 + 1 / 4 + 1 / 8 + 1 / 9 + 1 / 12 + 1 / 18 + 1 / 24 : ℚ) = 1 := by norm_num
example : checkWitness [3, 4, 8, 9, 12, 18, 24] = true := by decide
example : IsGrahamSum 78 := isGrahamSum_of_checkWitness (l := [3, 4, 8, 9, 12, 18, 24]) (by decide)

/-- The checker rejects a repeated entry, an entry `1`, and a wrong reciprocal sum. -/
example : checkWitness [2, 4, 4] = false := by decide
example : checkWitness [1] = false := by decide
example : checkWitness [2, 3, 7] = false := by decide

/-- The three steps from `11 = 2 + 3 + 6`: `24 = 2·11 + 2`, `57 = 4·11 + 13`, `99 = 4·11 + 55`. -/
theorem eleven : IsGrahamSum 11 := isGrahamSum_of_checkWitness (l := [2, 3, 6]) (by decide)
example : IsGrahamSum 24 := eleven.two_mul_add_two
example : IsGrahamSum 57 := eleven.four_mul_add_thirteen
example : IsGrahamSum 99 := eleven.four_mul_add_fiftyfive

/-- There are `289` witness lists, for `m = 78, …, 366`; the last base case and the first
inductive one. -/
example : witnesses.length = 289 := by decide +kernel
example : IsGrahamSum 366 := isGrahamSum_of_mem_range (by norm_num) le_rfl
example : IsGrahamSum 367 := isGrahamSum_of_le 367 (by norm_num)

/-- info: 'ErdosSwarm.Erdos283.graham' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos283.graham

/--
info: 'ErdosSwarm.Results.erdos_283_variants_graham' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_283_variants_graham

/-- info: 'ErdosSwarm.Erdos283.isGrahamSum_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos283.isGrahamSum_of_le

/-- info: 'ErdosSwarm.Erdos283.IsGrahamSum.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos283.IsGrahamSum.scale

/-- info: 'ErdosSwarm.Erdos283.witnesses_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos283.witnesses_check

/--
info: 'ErdosSwarm.Erdos283.isGrahamSum_of_checkWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ErdosSwarm.Erdos283.isGrahamSum_of_checkWitness
