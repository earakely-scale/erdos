import ErdosSwarm

/-!
# Check: Erdős #707, `counterexample_prime` and `counterexample_hall`

Restates the two Formal Conjectures statements through the root import, with `_root_`-qualified
names so that no `ErdosSwarm` declaration can shadow them, and closes them with the exported
results. It also checks the two core lemmas and the consequence of the Baer count
(`odd_card_and_mapsTo_of_three_le_m`, built on `m_eq_of_neg_not_mem` of `Erdos707MianChowla`).
-/

open ErdosSwarm.Erdos707.MianChowla

example : type_of% @_root_.Erdos707.erdos_707.variants.counterexample_prime :=
  ErdosSwarm.Results.erdos_707_variants_counterexample_prime
example : type_of% @_root_.Erdos707.erdos_707.variants.counterexample_hall :=
  ErdosSwarm.Results.erdos_707_variants_counterexample_hall

-- The upstream statements, token for token (their binder `hA` is unused here).
set_option linter.unusedVariables false in
example : ∀ (A : Set ℕ) (hA : A = {1, 2, 4, 8}), Finite A ∧ IsSidon A ∧
    ∀ (B : Set ℕ) (p : ℕ), Prime p → A ⊆ B → ¬IsPerfectDifferenceSet B (p ^ 2 + p + 1) :=
  ErdosSwarm.Results.erdos_707_variants_counterexample_prime
set_option linter.unusedVariables false in
example : ∀ (A : Set ℕ) (hA : A = {1, 3, 9, 10, 13}), Finite A ∧ IsSidon A ∧
    ∀ (B : Set ℕ) (n : ℕ), 0 < n → A ⊆ B → ¬IsPerfectDifferenceSet B n :=
  ErdosSwarm.Results.erdos_707_variants_counterexample_hall

/-- The core statements. -/
example (B : Set ℕ) (n : ℕ) (hn : 0 < n) (hA : ({1, 3, 9, 10, 13} : Set ℕ) ⊆ B) :
    ¬ IsPerfectDifferenceSet B n :=
  not_isPerfectDifferenceSet_of_hall_subset B n hn hA
example (B : Set ℕ) (p : ℕ) (hp : Prime p) (hA : ({1, 2, 4, 8} : Set ℕ) ⊆ B) :
    ¬ IsPerfectDifferenceSet B (p ^ 2 + p + 1) :=
  not_isPerfectDifferenceSet_of_prime B p hp hA

/-- Three absolute points on a line force `#D` odd and `d ↦ 2d + t` to map `D` into itself. -/
example {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (hP : IsPDS D)
    (hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0) (hcard : D.card * (D.card - 1) + 1 = n) (t : ZMod n)
    (h3 : 3 ≤ (D.filter fun d => 2 * d + t ∈ D).card) :
    Odd D.card ∧ ∀ d ∈ D, 2 * d + t ∈ D :=
  odd_card_and_mapsTo_of_three_le_m hP hodd hcard h3

/-- The prime hypothesis matters: modulo `7 = 2 ^ 2 + 2 + 1`, `{1, 2, 4}` is a perfect difference
set and `8 ≡ 1`, so `{1, 2, 4, 8}` meets it in three residues only; modulo `21 = 4 ^ 2 + 4 + 1`
(`4` not prime) the doubling orbit `{1, 2, 4, 8, 16}` is the only candidate and it repeats the
difference `14 = 16 - 2 = 1 - 8`. Both facts are checked by `decide`. -/
example : ((8 : ℕ) : ZMod (2 ^ 2 + 2 + 1)) = 1 := by decide
example : (16 : ZMod 21) - 2 = 1 - 8 := by decide

#print axioms ErdosSwarm.Results.erdos_707_variants_counterexample_prime
#print axioms ErdosSwarm.Results.erdos_707_variants_counterexample_hall
#print axioms not_isPerfectDifferenceSet_of_hall_subset
#print axioms not_isPerfectDifferenceSet_of_prime
#print axioms odd_card_and_mapsTo_of_three_le_m
