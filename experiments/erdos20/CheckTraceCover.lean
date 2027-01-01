import ErdosSwarm

/-! Trace cover and matching bounds for an arbitrary number of petals. -/

open Finset ErdosSwarm.Erdos20

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {A S : Finset α}
  {a d n : ℕ}

example (hf : ¬ HasFlower (a+2) T) : MatchingBound T (a+1) :=
  matchingBound_of_no_flower hf

example (hf : ¬ HasFlower (a+2) T) (ha : A ∈ T) (hs : S ⊆ A) (hne : S.Nonempty) :
    MatchingBound (missingLink T A S) a := matchingBound_missingLink hf ha hs hne

example (hf : ¬ HasFlower 3 T) (ha : A ∈ T) (hs : S ⊆ A) (hne : S.Nonempty) :
    MatchingBound (missingLink T A S) 1 := matchingBound_missingLink hf ha hs hne

example (hf : ¬ HasFlower (a+2) T) :
    ¬ HasFlower (a+2) (missingLink T A S) := no_flower_missingLink hf A S

example (hu : ∀ B ∈ T, B.card = n) (ha : A ∈ T) (hs : S ⊆ A) :
    (missingLink T A S).card = #{B ∈ T | A \ B = S} ∧
    ∀ B ∈ missingLink T A S, B.card = S.card :=
  ⟨missingLink_card T A S,missingLink_uniform hu ha hs⟩

example (hu : ∀ B ∈ T, B.card = n) (ha : A ∈ T) :
    (missingLink T A ∅).card = #{B ∈ T | A \ B = ∅} ∧
    ∀ B ∈ missingLink T A ∅, B.card = 0 :=
  ⟨missingLink_card T A ∅,missingLink_uniform hu ha (empty_subset A)⟩

example (hn : 0 < n) (hu : ∀ B ∈ T, B.card = n) (hm : MatchingBound T d)
    (w : ℕ → ℚ) (hp : ∀ j, 0 ≤ w j)
    (hw : ∀ B ∈ T, ∀ S ⊂ B, ((missingLink T B S).card : ℚ) ≤ w S.card) :
    (T.card : ℚ) ≤ d * ∑ j ∈ range n, (n.choose j : ℚ) * w j :=
  trace_cover_le hn hu hm w hp hw

#print axioms matchingBound_of_no_flower
#print axioms missingLink_card
#print axioms missingLink_uniform
#print axioms no_flower_missingLink
#print axioms matchingBound_missingLink
#print axioms trace_cover_le
