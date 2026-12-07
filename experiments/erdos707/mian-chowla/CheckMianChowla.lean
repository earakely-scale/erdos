import ErdosSwarm

/-!
# Check: Erdős #707 via `{1, 2, 4, 8, 13}`

Restates the four Formal Conjectures statements through the root import, with `_root_`-qualified
names so that no `ErdosSwarm` declaration can shadow them, and closes them with the exported
results. It also checks the core lemma, the Baer count for every `t` and the transfer it uses.
-/

open ErdosSwarm.Erdos707.MianChowla

-- The upstream statement, token for token (its binder `h` is unused upstream too).
set_option linter.unusedVariables false in
example : (∀ (A : Set ℕ) (h : A.Finite), IsSidon A →
    ∃ᵉ (B : Set ℕ) (n > 0), A ⊆ B ∧ IsPerfectDifferenceSet B n) ↔ False :=
  ErdosSwarm.Results.erdos_707_main

example : type_of% @_root_.Erdos707.erdos_707 := ErdosSwarm.Results.erdos_707_main
example : type_of% @_root_.Erdos707.erdos_707.variants.prime_power :=
  ErdosSwarm.Results.erdos_707_variants_prime_power
example : type_of% @_root_.Erdos707.erdos_707.variants.prime :=
  ErdosSwarm.Results.erdos_707_variants_prime
example : type_of% @_root_.Erdos707.erdos_707.variants.counterexample_mian_chowla :=
  ErdosSwarm.Results.erdos_707_variants_counterexample_mian_chowla

/-- The core statement, restated with the signature in the task. -/
example (B : Set ℕ) (n : ℕ) (hn : 0 < n) (hA : ({1, 2, 4, 8, 13} : Set ℕ) ⊆ B) :
    ¬ IsPerfectDifferenceSet B n :=
  not_isPerfectDifferenceSet_of_subset B n hn hA

/-- Baer's count on a non-absolute line, for every `t`. -/
example {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (hP : IsPDS D)
    (hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0) (hcard : D.card * (D.card - 1) + 1 = n) (t : ZMod n)
    (ht : -t ∉ D) :
    (Even D.card → (D.filter fun d => 2 * d + t ∈ D).card = 0 ∨
        (D.filter fun d => 2 * d + t ∈ D).card = 2) ∧
      (Odd D.card → (D.filter fun d => 2 * d + t ∈ D).card = 1 ∨
        (D.filter fun d => 2 * d + t ∈ D).card = D.card) :=
  m_eq_of_neg_not_mem hP hodd hcard ht

/-- An absolute line carries one absolute point. -/
example {n : ℕ} (D : Finset (ZMod n)) (hP : IsPDS D) (f : ZMod n) (hf : f ∈ D) :
    (D.filter fun d => 2 * d + -f ∈ D).card = 1 :=
  m_neg hP hf

/-- Baer's count, the combined form used for `{1, 2, 4, 8, 13}`. -/
example {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (hP : IsPDS D)
    (hodd : ∀ x : ZMod n, 2 * x = 0 → x = 0) (hcard : D.card * (D.card - 1) + 1 = n) (t : ZMod n) :
    (D.filter fun d => 2 * d + t ∈ D).card ≤ 2 ∨ (D.filter fun d => 2 * d + t ∈ D).card = D.card :=
  m_le_two_or_eq_card hP hodd hcard t

/-- Sanity checks on two perfect difference sets modulo 7 (Singer, q = 2, k = 3 odd). For
`{0, 1, 3}`, `-0 = 0 ∈ D`, so `t = 0` is an absolute line and `m 0 = 1`. For `{1, 2, 4}`,
`0 ∉ D` and `D` is closed under doubling, the `m 0 = k` case. -/
example : (({0, 1, 3} : Finset (ZMod 7)).filter fun d => 2 * d + 0 ∈ ({0, 1, 3} : Finset (ZMod 7))).card
    = 1 := by decide
example : (({1, 2, 4} : Finset (ZMod 7)).filter fun d => 2 * d + 0 ∈ ({1, 2, 4} : Finset (ZMod 7))).card
    = 3 := by decide

#print axioms ErdosSwarm.Results.erdos_707_main
#print axioms ErdosSwarm.Results.erdos_707_variants_prime_power
#print axioms ErdosSwarm.Results.erdos_707_variants_prime
#print axioms ErdosSwarm.Results.erdos_707_variants_counterexample_mian_chowla
#print axioms not_isPerfectDifferenceSet_of_subset
#print axioms m_eq_of_neg_not_mem
#print axioms m_le_two_or_eq_card
