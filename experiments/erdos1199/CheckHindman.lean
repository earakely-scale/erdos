import ErdosSwarm

/-!
# Check: Erdős #1199, `erdos_1199.variants.three`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1199/CheckHindman.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1199.erdos_1199.variants.three :=
  ErdosSwarm.Results.erdos_1199_variants_three

example : type_of% @_root_.Erdos1199.erdos_1199.variants.three :=
  ErdosSwarm.Erdos1199.erdos_1199_variants_three

-- The same statement, written out token for token as in FC 1199.lean:54-56.
section Literal

open Pointwise Erdos1199

example :
    ∃ (color : ℕ → Fin 3), ∀ (A : Set ℕ),
    A.Infinite → ∃ n ∈ (A+A), ∃ m ∈ (A+A), color n ≠ color m :=
  ErdosSwarm.Results.erdos_1199_variants_three

end Literal

section Colouring

open ErdosSwarm.Erdos1199

-- The colour is `(⌊log₂ n⌋ + 2 · (second binary digit)) mod 3`.
example (n : ℕ) : (color n : ℕ) = (Nat.log 2 n + hi n) % 3 := rfl
example (n : ℕ) : hi n = if 3 * 2 ^ Nat.log 2 n ≤ 2 * n then 2 else 0 := rfl

-- Small values: 5 ↦ 2 (binary 101), 6 ↦ 1 (110), 8 ↦ 0 (1000), 12 ↦ 2 (1100).
example : (color 5 : ℕ) = 2 := by
  show (Nat.log 2 5 + hi 5) % 3 = 2
  rw [hi, log_eq_of_bounds (n := 5) (L := 2) (by norm_num) (by norm_num)]; decide
example : (color 6 : ℕ) = 1 := by
  show (Nat.log 2 6 + hi 6) % 3 = 1
  rw [hi, log_eq_of_bounds (n := 6) (L := 2) (by norm_num) (by norm_num)]; decide
example : (color 8 : ℕ) = 0 := by
  show (Nat.log 2 8 + hi 8) % 3 = 0
  rw [hi, log_eq_of_bounds (n := 8) (L := 3) (by norm_num) (by norm_num)]; decide
example : (color 12 : ℕ) = 2 := by
  show (Nat.log 2 12 + hi 12) % 3 = 2
  rw [hi, log_eq_of_bounds (n := 12) (L := 3) (by norm_num) (by norm_num)]; decide

-- The key step, with the instance `a = 1`, `b = 4`: colours of `5` and `8` differ.
example {a b : ℕ} (ha : 1 ≤ a) (hab : 4 * a ≤ b) : color (a + b) ≠ color (b + b) :=
  color_add_ne ha hab
example : color 5 ≠ color 8 := color_add_ne (a := 1) (b := 4) le_rfl le_rfl

end Colouring

/--
info: 'ErdosSwarm.Results.erdos_1199_variants_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1199_variants_three

/--
info: 'ErdosSwarm.Erdos1199.color_add_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1199.color_add_ne
