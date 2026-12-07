import ErdosSwarm

/-!
# Check: Erdős #942, `Erdos942.erdos_942.variants.limsup`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos942/limsup/CheckLimsup.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos942.erdos_942.variants.limsup :=
  @ErdosSwarm.Results.erdos_942_variants_limsup

-- The same statement, written out token for token as in FC 942.lean:51.
section Literal

open Nat Filter Topology Erdos942

example :
    atTop.limsup (((fun (n : ℕ) ↦ (n : ℕ∞)) ∘ erdos_942.h)) = ⊤ :=
  ErdosSwarm.Erdos942.limsup_h_eq_top

end Literal

-- Small values: `[4, 9)` holds the powerful numbers 4 and 8; `[121, 144)` holds 121, 125, 128.
example : Erdos942.erdos_942.h 2 = 2 := by decide +kernel
example : Erdos942.erdos_942.h 11 = 3 := by decide +kernel

-- The ingredients.
example (a p : ℕ) : Nat.Powerful (a ^ 2 * p ^ 3) := ErdosSwarm.Erdos942.powerful_sq_mul_cube a p

example (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : a ^ 2 * 2 ^ 3 ≠ b ^ 2 * 3 ^ 3 := fun h =>
  absurd (ErdosSwarm.Erdos942.eq_of_sq_mul_cube_eq ha hb Nat.prime_two Nat.prime_three h)
    (by norm_num)

example (e : ℕ) : Erdos942.erdos_942.h e + Erdos942.erdos_942.h (e + 1) =
    ((Finset.Ico (e ^ 2) ((e + 2) ^ 2)).filter Nat.Powerful).card :=
  ErdosSwarm.Erdos942.h_add_h e

example (k N : ℕ) : ∃ e ≥ N, 2 * k ≤ Erdos942.erdos_942.h e + Erdos942.erdos_942.h (e + 1) :=
  ErdosSwarm.Erdos942.exists_two_mul_le_h_add_h k N

#print axioms ErdosSwarm.Results.erdos_942_variants_limsup
#print axioms ErdosSwarm.Erdos942.limsup_h_eq_top
