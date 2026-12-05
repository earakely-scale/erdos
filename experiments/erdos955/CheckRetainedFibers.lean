import ErdosSwarm

/-! Root-import checks for the simultaneous aliquot fibre bound in Erdős problem 955. -/

namespace CheckRetainedFibers

open Finset Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

open scoped Classical in
example {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ X : ℕ in atTop,
      ∃ E ⊆ Ioc 0 X, (E.card : ℝ) ≤ η * X ∧ ∀ a : ℕ,
        (((Ioc 0 X \ E).filter fun n => s n = a).card : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) :=
  exists_exceptional_card_aliquot_fibers_le hη

-- Use finite tests for the same factorization and divisor-gap conditions as the theorem.
private def retained (X L K D : ℕ) : Finset ℕ :=
  ((Ioc 0 X).filter fun n => ∃ p ∈ Iic L, p.Prime ∧ p ∣ n ∧ ¬p ^ 2 ∣ n) \
    (largeSquareInputs X K ∪ divisorWindowInputs X D X.sqrt)

private theorem mem_retained {X L K D n : ℕ} :
    n ∈ retained X L K D ↔ n ∈ Ioc 0 X ∧ GoodFactorizationInput L K n ∧ DivisorGap X D n := by
  by_cases hn : n ∈ Ioc 0 X
  · simp only [retained, Finset.mem_sdiff, mem_filter, mem_Iic, mem_union, mem_largeSquareInputs,
      mem_divisorWindowInputs, hn, true_and, GoodFactorizationInput, mem_Ioc, not_or]
    rw [← not_divisorGap_iff, not_not]
    grind
  · simp [retained, hn]

-- At X=46 the window is (5,6]. The input 46 is included and output 50 exceeds X.
example : (Ioc 0 46 \ retained 46 5 2 5).card = 29 ∧ 46 ∈ retained 46 5 2 5 ∧
    (retained 46 5 2 5).filter (fun n => s n = 0) = ∅ ∧
    (retained 46 5 2 5).filter (fun n => s n = 1) = {2, 3, 5} ∧
    (retained 46 5 2 5).filter (fun n => s n = 22) = {20, 38} ∧
    (retained 46 5 2 5).filter (fun n => s n = 50) = {40} := by
  decide +kernel

#print axioms exists_divisorGap_fiber_le_rpow
#print axioms exists_exceptional_card_aliquot_fibers_le

end CheckRetainedFibers
