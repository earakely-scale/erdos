import ErdosSwarm

/-!
Root-only fixture for Erdős #185 `variants.moser` (module `ErdosSwarm/Erdos185Moser.lean`).
-/

open Filter Asymptotics Finset
open Erdos185

/-- FC `erdos_185.variants.moser` (FormalConjectures/ErdosProblems/185.lean:65-66), restated
token for token and proved from the module export. -/
example :
    (fun n : ℕ => (3 : ℝ) ^ n / √n) =O[atTop] fun n : ℕ => (f3 n : ℝ) :=
  ErdosSwarm.Erdos185.erdos_185_variants_moser

/-- The same statement, from the one-line Results export. -/
example :
    (fun n : ℕ => (3 : ℝ) ^ n / √n) =O[atTop] fun n : ℕ => (f3 n : ℝ) :=
  ErdosSwarm.Results.erdos_185_variants_moser

/-- The finite form, for every `n`: `3ⁿ ≤ 2(4⌊√n⌋ + 3)·f₃(n)`. -/
example (n : ℕ) : 3 ^ n ≤ 2 * (4 * Nat.sqrt n + 3) * f3 n :=
  ErdosSwarm.Erdos185.three_pow_le_f3 n

/-- Every level set `{x | #{i | xᵢ ≠ 1} = m}` is a candidate for `f3`, in FC's collinearity form. -/
example (n m : ℕ) :
    ∀ x ∈ ErdosSwarm.Erdos185.level n m, ∀ y ∈ ErdosSwarm.Erdos185.level n m,
      ∀ z ∈ ErdosSwarm.Erdos185.level n m, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({fun i => ((x i : ℕ) : ℝ), fun i => ((y i : ℕ) : ℝ),
        fun i => ((z i : ℕ) : ℝ)} : Set (Fin n → ℝ)) :=
  ErdosSwarm.Erdos185.level_lineFree n m

/-- The level set with one coordinate `≠ 1` in `{0,1,2}²` has `2·2 = 4` points, so `4 ≤ f₃(2)`. -/
example : 4 ≤ f3 2 := by
  have h : #(ErdosSwarm.Erdos185.level 2 1) = 4 := by decide
  simpa [h] using ErdosSwarm.Erdos185.card_level_le_f3 2 1

/-- The level set with two coordinates `≠ 1` in `{0,1,2}³` has `3·4 = 12` points, so
`12 ≤ f₃(3)`. -/
example : 12 ≤ f3 3 := by
  have h : #(ErdosSwarm.Erdos185.level 3 2) = 12 := by decide
  simpa [h] using ErdosSwarm.Erdos185.card_level_le_f3 3 2

/-- The second moment `∑ₓ (∑ᵢ g(xᵢ))² = 2n·3ⁿ` at `n = 2`: `36`, checked against the definition. -/
example : ∑ x : Fin 2 → Fin 3, (∑ i, ErdosSwarm.Erdos185.g (x i)) ^ 2 = 36 := by decide

example : ∑ x : Fin 2 → Fin 3, (∑ i, ErdosSwarm.Erdos185.g (x i)) ^ 2 = 2 * 2 * 3 ^ 2 :=
  ErdosSwarm.Erdos185.sum_sq_G 2

/-- info: 'ErdosSwarm.Erdos185.erdos_185_variants_moser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos185.erdos_185_variants_moser

/-- info: 'ErdosSwarm.Results.erdos_185_variants_moser' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_185_variants_moser

/-- info: 'ErdosSwarm.Erdos185.three_pow_le_f3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos185.three_pow_le_f3
