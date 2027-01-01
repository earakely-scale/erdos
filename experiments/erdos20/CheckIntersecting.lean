import ErdosSwarm

/-! # Root import checks for the intersecting family and link bounds -/

open Finset ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

variable {α : Type} [DecidableEq α] {T : Finset (Finset α)} {n : ℕ} (hn : 1 ≤ n)
include hn

example (h : FreeThree T n) : T.card ≤ f n 3 - 1 := h.card_le hn

example (h : FreeThree T n) (hi : ∀ A ∈ T, ∀ B ∈ T, ¬ Disjoint A B) :
    2 * T.card ≤ f n 3 - 1 := h.twice_card_le hn hi

example (h : FreeThree T (n + 1)) (x : α) : #{B ∈ T | x ∈ B} ≤ f n 3 - 1 :=
  h.degree_le hn x

example (h : FreeThree T (n + 1)) {A : Finset α} (ha : A ∈ T) (x : α) :
    2 * #{B ∈ T | A ∩ B = {x}} ≤ f n 3 - 1 := h.twice_single_le hn ha x

#print axioms FreeThree.card_le
#print axioms FreeThree.twice_card_le
#print axioms FreeThree.degree_le
#print axioms FreeThree.twice_single_le
