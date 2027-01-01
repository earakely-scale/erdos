import ErdosSwarm

/-! Tests of Sidon prefix counts and strict gap cutoffs. -/

open ErdosSwarm.Erdos39 Finset

example {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) {L a b : ℕ} {δ t : ℝ}
    (ht : 0 ≤ t)
    (h : ∀ j ∈ Icc a b, δ * 4 ^ j ≤ t * ((S ∩ range (4 ^ j * L)).card : ℝ) ^ 2) :
    ((b + 1 - a : ℕ) : ℝ) * δ ≤ 4 * t * (S.card + 2 * ((shortGaps S L).card : ℝ)) :=
  dense_prefixes_le_shortGaps hS ht h

example (S : Finset ℕ) : shortGaps S 0 = ∅ := by
  ext d
  simp [mem_shortGaps]

example : shortGaps {1, 2, 4} 3 = {1, 2} := by decide
example : shortGaps {1, 2, 4} 4 = {1, 2, 3} := by decide

#print axioms mem_shortGaps
#print axioms card_shortGaps
#print axioms dense_prefixes_le_shortGaps
