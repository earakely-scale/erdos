import ErdosSwarm

/-! Bounds for fixed traces and for complementary single hits. -/

open Finset ErdosSwarm.Erdos20 ErdosSwarm.Erdos20.FreeThree
open _root_.Erdos20 (f)

variable {α : Type} [DecidableEq α] {T : Finset (Finset α)} {A K : Finset α} {n : ℕ}

example (h : FreeThree T n) (ha : A ∈ T) (hk : K.card < n) :
    2 * #{B ∈ T | A ∩ B = K} ≤ f (n - K.card) 3 - 1 :=
  h.twice_trace_le ha hk

example (h : FreeThree T n) (ha : A ∈ T) (hn : 0 < n) :
    2 * #{B ∈ T | A ∩ B = ∅} ≤ f n 3 - 1 := by
  simpa only [card_empty, Nat.sub_zero, traceClass] using
    h.twice_trace_le ha (show (∅ : Finset α).card < n from hn)

example (h : FreeThree T 4) (ha : A ∈ T) (hk : K.card = 2) :
    #{B ∈ T | A ∩ B = K} ≤ 3 := by
  have b := h.twice_trace_le ha (show K.card < 4 by omega)
  rw [hk, show 4 - 2 = (2 : ℕ) by rfl, f_two_three] at b
  unfold traceClass at b
  omega

example (h : FreeThree T 4) (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q)
    (ha : A ∈ T) {x : α} (hx : x ∈ A) (hk : K.card = 2) (hn : x ∉ K)
    (hb : 2 ≤ #{B ∈ T | A ∩ B = K}) : #{B ∈ T | A ∩ B = {x}} ≤ 8 :=
  h.single_le_eight hi ha hx hk hn hb

#print axioms ErdosSwarm.Erdos20.FreeThree.core_bound
#print axioms ErdosSwarm.Erdos20.FreeThree.trace_meet
#print axioms ErdosSwarm.Erdos20.FreeThree.twice_trace_le
#print axioms ErdosSwarm.Erdos20.FreeThree.pair_bound
#print axioms ErdosSwarm.Erdos20.FreeThree.single_le_eight
