import ErdosSwarm

/-!
# Check: Erdős #1148, the weaker form

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1148/weaker/CheckWeaker.lean`
-/

open Erdos1148

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1148.erdos_1148.variants.weaker :=
  ErdosSwarm.Results.erdos_1148_variants_weaker

-- The same statement, written out as in FC 1148.lean.
example : ∀ n, erdos_1148_weaker_prop n :=
  ErdosSwarm.Results.erdos_1148_variants_weaker

-- The definition, unfolded token for token.
example (n : ℕ) : ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    (x ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (y ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (z ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n :=
  ErdosSwarm.Erdos1148.weaker n

-- The integer form with `⌊√n⌋`.
example (n : ℕ) : ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    x ^ 2 ≤ n + 2 * Nat.sqrt n ∧ y ^ 2 ≤ n + 2 * Nat.sqrt n ∧ z ^ 2 ≤ n + 2 * Nat.sqrt n :=
  ErdosSwarm.Erdos1148.exists_sq_add_sq_sub_sq n

-- 6563 has no representation with all squares ≤ n (FC `variants.lower_bound`), but it has one
-- within n + 2√n: ⌊√6563⌋ = 81, 6563 = 81² + 2, so (x, y, z) = (82, 80, 81).
example : Nat.sqrt 6563 = 81 ∧ 6563 = 82 ^ 2 + 80 ^ 2 - 81 ^ 2 ∧
    82 ^ 2 ≤ 6563 + 2 * Nat.sqrt 6563 ∧ 80 ^ 2 ≤ 6563 + 2 * Nat.sqrt 6563 ∧
    81 ^ 2 ≤ 6563 + 2 * Nat.sqrt 6563 := by
  have h : Nat.sqrt 6563 = 81 := Nat.sqrt_add_eq (a := 2) 81 (by norm_num)
  refine ⟨h, by norm_num, ?_, ?_, ?_⟩ <;> omega

#print axioms ErdosSwarm.Results.erdos_1148_variants_weaker
#print axioms ErdosSwarm.Erdos1148.weaker
#print axioms ErdosSwarm.Erdos1148.exists_sq_add_sq_sub_sq
