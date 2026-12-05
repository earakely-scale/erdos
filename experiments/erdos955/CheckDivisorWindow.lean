import ErdosSwarm

/-! # Root-import checks for the conditional Pollack–Pomerance–Thompson bound -/

namespace CheckDivisorWindow

open Finset Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical Topology

example : DivisorWindowHypothesis ↔
    ∀ η > (0 : ℝ), ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => ∃ d : ℕ, d ∣ n ∧
        ⌊(X : ℝ) ^ ((1 / 2 : ℝ) - δ)⌋₊ < d ∧ d ≤ X.sqrt).card : ℝ) ≤ η * X :=
  Iff.rfl

example : DivisorWindowHypothesis →
    type_of% @_root_.Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound :=
  pollack_pomerance_thompson_bound_of_divisorWindow

example (hwindow : DivisorWindowHypothesis) (A : Set ℕ)
    (hA : ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ Real.sqrt t) :
    {n : ℕ | s n ∈ A}.HasDensity 0 := by
  apply pollack_pomerance_thompson_bound_of_divisorWindow hwindow A (fun _ => 0) tendsto_const_nhds
  simpa only [add_zero, ← Real.sqrt_eq_rpow] using hA

#print axioms eventually_card_truncated_preimage_le_of_divisorGap
#print axioms pollack_pomerance_thompson_bound_of_divisorWindow

end CheckDivisorWindow
