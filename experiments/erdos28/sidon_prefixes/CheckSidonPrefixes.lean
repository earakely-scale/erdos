import ErdosSwarm

/-! # Strict prefix counts and ordered representations for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset
open scoped Pointwise

example {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) :
    (S + S).card = (S.card + 1).choose 2 :=
  card_add_self_eq_choose_of_isSidon hS

example (S : Finset ℕ) : IsSidon (S : Set ℕ) ↔ (S + S).card = (S.card + 1).choose 2 :=
  isSidon_iff_card_add_self_eq_choose S

example (A : Set ℕ) (N : ℕ) :
    prefixCount (A + A) N ≤ (prefixCount A N + 1).choose 2 :=
  prefixCount_add_self_le_choose A N

example {A : Set ℕ} (hA : IsSidon A) (N : ℕ) :
    (prefixCount A N + 1).choose 2 ≤ prefixCount (A + A) (2 * N) :=
  choose_le_prefixCount_add_self hA N

example (A : Set ℕ) : IsSidon A ↔ ∀ n, sumRep A n ≤ 2 :=
  isSidon_iff_sumRep_le_two A

example (A : Set ℕ) :
    prefixCount (A + A) 0 = 0 ∧ (prefixCount A 0 + 1).choose 2 = 0 := by simp

private theorem prefix_coe_finset (S : Finset ℕ) (N : ℕ) :
    prefixCount (S : Set ℕ) N = (S.filter (· < N)).card := by
  rw [prefixCount, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

private def marks : Finset ℕ := {0, 1, 3}

private theorem marks_sidon : IsSidon (marks : Set ℕ) := by
  have hsums : (marks + marks).card = 6 := by decide
  exact (isSidon_iff_card_add_self_eq_choose marks).mpr (hsums.trans (by decide))

example : (marks + marks).card = 6 := (card_add_self_eq_choose_of_isSidon marks_sidon).trans
  (by decide)

example : ∀ n, sumRep (marks : Set ℕ) n ≤ 2 :=
  (isSidon_iff_sumRep_le_two _).mp marks_sidon

-- At N = 2, the prefix contains 0 and 1. Its three unordered pairs give
-- sums 0, 1, 2. The full set also represents 3 below the doubled cutoff.
example : prefixCount ((marks : Set ℕ) + (marks : Set ℕ)) 2 = 2 ∧
    (prefixCount (marks : Set ℕ) 2 + 1).choose 2 = 3 ∧
    prefixCount ((marks : Set ℕ) + (marks : Set ℕ)) 4 = 4 := by
  rw [← coe_add]
  simp only [prefix_coe_finset]
  decide

private def triple : Finset ℕ := {0, 1, 2}

-- All six unordered pairs sum below 5, and 0+2 = 1+1 leaves five distinct sums.
example : prefixCount ((triple : Set ℕ) + (triple : Set ℕ)) 5 <
    (prefixCount (triple : Set ℕ) 5 + 1).choose 2 := by
  rw [← coe_add]
  simp only [prefix_coe_finset]
  decide

example : sumRep (triple : Set ℕ) 2 = 3 := by
  rw [sumRep_eq_twice_strictSumCount]
  decide

example : ¬ IsSidon (triple : Set ℕ) := by
  have hsums : (triple + triple).card = 5 := by decide
  have hpairs : (triple.card + 1).choose 2 = 6 := by decide
  rw [isSidon_iff_card_add_self_eq_choose, hsums, hpairs]
  decide

#print axioms card_add_self_eq_choose_of_isSidon
#print axioms isSidon_iff_card_add_self_eq_choose
#print axioms prefixCount_add_self_le_choose
#print axioms choose_le_prefixCount_add_self
#print axioms isSidon_iff_sumRep_le_two
