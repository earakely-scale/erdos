import ErdosSwarm

/-! Conditional two-gap bound and the specialization to r = 4 and q = 16. -/

open Finset ErdosSwarm.Erdos30

example {K : Type*} [Field K] {q r : ℕ}
    (hr : 1 < r) (hrq : r < q) (S : Finset (ZMod (q ^ 2 + q + 1)))
    (hs : IsSidon (S : Set (ZMod (q ^ 2 + q + 1)))) (hc : S.card = q + 1)
    (h0 : 0 ∈ S) (h2 : 2 ∈ S) (hr2 : ↑(2 * r : ℕ) ∈ S) (hq2 : ↑(2 * q : ℕ) ∈ S)
    (hcover : ∀ (T : Finset (ZMod (q ^ 2 + q + 1))) (z : ZMod (q ^ 2 + q + 1)),
      (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 2 * q ≤ T.card + 1)
    (a b w : ℕ → K) (hw : ∀ g ∈ cyclicGaps S, 2 * q - 2 ≤ g → w g ≠ 0)
    (ha : ∑ g ∈ (cyclicGaps S).filter (2 * q - 2 ≤ ·), w g * a g = 0)
    (hb : ∑ g ∈ (cyclicGaps S).filter (2 * q - 2 ≤ ·), w g * b g = 0)
    (hd : a (2 * q - 1) * b (2 * q + 1) ≠ b (2 * q - 1) * a (2 * q + 1)) :
    q + 1 ≤ _root_.Erdos30.h (q ^ 2 - q) :=
  card_le_h_of_two_gap_moments hr hrq S hs hc h0 h2 hr2 hq2 hcover a b w hw ha hb hd

example {K : Type*} [Field K] (S : Finset (ZMod 273))
    (hs : IsSidon (S : Set (ZMod 273))) (hc : S.card = 17)
    (h0 : 0 ∈ S) (h2 : 2 ∈ S) (h8 : 8 ∈ S) (h32 : 32 ∈ S)
    (hcover : ∀ (T : Finset (ZMod 273)) (z : ZMod 273),
      (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 32 ≤ T.card + 1)
    (a b w : ℕ → K) (hw : ∀ g ∈ cyclicGaps S, 30 ≤ g → w g ≠ 0)
    (ha : ∑ g ∈ (cyclicGaps S).filter (30 ≤ ·), w g * a g = 0)
    (hb : ∑ g ∈ (cyclicGaps S).filter (30 ≤ ·), w g * b g = 0)
    (hd : a 31 * b 33 ≠ b 31 * a 33) :
    17 ≤ _root_.Erdos30.h 240 :=
  card_le_h_of_two_gap_moments (r := 4) (q := 16) (by decide) (by decide) S hs hc h0 h2
    (by norm_num; exact h8) (by norm_num; exact h32) hcover a b w hw ha hb hd

#print axioms card_le_h_of_two_gap_moments
