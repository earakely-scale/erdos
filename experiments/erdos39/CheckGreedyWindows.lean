import ErdosSwarm

/-! # Window counts using only the project root -/

open Finset ErdosSwarm.Erdos39

example {N : ℕ} {W : Finset ℕ} (h : W ⊆ Icc 1 N) :
    6 * W.card ≤ #{t ∈ greedySidonStage N ×ˢ (greedySidonStage N ×ˢ greedySidonStage N) |
      t.1 + t.2.1 + t.2.2 - 2 * min t.1 (min t.2.1 t.2.2) ∈ W} +
        6 * ((greedySidonStage N).card ^ 2 + (greedySidonStage N).card) :=
  greedy_window_bound h

example : 6 * (∅ : Finset ℕ).card ≤ windowCount (greedySidonStage 0) ∅ +
    6 * ((greedySidonStage 0).card ^ 2 + (greedySidonStage 0).card) :=
  greedy_window_bound (empty_subset _)

example : 6 * 7 ≤ windowCount (greedySidonStage 20) (Ioc 8 15) +
    6 * ((greedySidonStage 20).card ^ 2 + (greedySidonStage 20).card) :=
  greedy_window_bound (W := Ioc 8 15) (N := 20) (by decide)

#print axioms greedy_window_bound
