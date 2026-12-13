import ErdosSwarm

/-!
# Check: Erdős #83, `erdos_83.variants.extremal`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos83/extremal/CheckExtremal.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos83.erdos_83.variants.extremal :=
  ErdosSwarm.Results.erdos_83_variants_extremal

example : type_of% @_root_.Erdos83.erdos_83.variants.extremal :=
  ErdosSwarm.Erdos83.erdos_83_variants_extremal

-- The same statement, written out token for token as in FC 83.lean:75-78.
section Literal

open Erdos83

example (n : ℕ) :
    ∃ F : Finset (Finset (Fin (4 * n))), (∀ A ∈ F, A.card = 2 * n) ∧
      (∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A ∩ B).card) ∧
      F.card = ((4 * n).choose (2 * n) - (2 * n).choose n ^ 2) / 2 :=
  ErdosSwarm.Results.erdos_83_variants_extremal n

end Literal

section Family

open ErdosSwarm.Erdos83

-- Membership in the family, and the counting identity behind the bound.
example (n : ℕ) (A : Finset (Fin (4 * n))) :
    A ∈ family n ↔ A.card = 2 * n ∧ n + 1 ≤ (A ∩ low n).card :=
  mem_family

example (n : ℕ) : 2 * (family n).card + (2 * n).choose n ^ 2 = (4 * n).choose (2 * n) :=
  two_mul_card_family_add n

-- Small cases, computed independently by `decide`: n = 1 gives the single set {0, 1}, and n = 2
-- gives (70 - 36) / 2 = 17 sets.
example : (family 1).card = 1 := by decide

example : family 1 = {{0, 1}} := by decide

example : (family 2).card = 17 := by decide

example : ((4 * 2).choose (2 * 2) - (2 * 2).choose 2 ^ 2) / 2 = 17 := by decide

example : ∀ A ∈ family 2, ∀ B ∈ family 2, 2 ≤ (A ∩ B).card := by decide +kernel

-- `card_family` gives the same count at n = 2.
example : (family 2).card = ((4 * 2).choose (2 * 2) - (2 * 2).choose 2 ^ 2) / 2 := card_family 2

end Family

/--
info: 'ErdosSwarm.Results.erdos_83_variants_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_83_variants_extremal

/--
info: 'ErdosSwarm.Erdos83.two_mul_card_family_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos83.two_mul_card_family_add
