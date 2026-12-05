import ErdosSwarm.Erdos955FixedExponent

/-!
# The Pollack–Pomerance–Thompson bound from a divisor window

The paper proof in `experiments/erdos955/divisor-window/NOTES.md` supplies the
one-sided window estimate below. This module takes that estimate as a hypothesis.
It extends the fixed-exponent argument in `Erdos955FixedExponent` to target
counts of size `X ^ (1/2 + ε(X))` for any real-valued `ε` tending to zero.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open scoped Classical Topology

/-- Given any error tolerance, a fixed window just below the square root contains
a divisor of at most that fraction of the positive inputs, for all large `X`. -/
def DivisorWindowHypothesis : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ X : ℕ in atTop,
    (((Ioc 0 X).filter fun n => ∃ d : ℕ, d ∣ n ∧
      ⌊(X : ℝ) ^ ((1 / 2 : ℝ) - δ)⌋₊ < d ∧ d ≤ X.sqrt).card : ℝ) ≤ η * X

/-- The lower endpoint is open and the integer square-root endpoint is included. -/
theorem not_divisorGap_iff {X D n : ℕ} :
    ¬DivisorGap X D n ↔ ∃ d : ℕ, d ∣ n ∧ D < d ∧ d ≤ X.sqrt := by
  simp only [DivisorGap, not_forall, not_le, exists_prop, and_comm]

/-- Conditional on the divisor-window estimate, the pinned Pollack–Pomerance–Thompson
bound holds. A gap of width `δ` saves `X ^ δ` in each retained fiber. The two divisor
counts, the harmonic sum, and the target's excess exponent each cost at most a constant
times `X ^ (δ/8)`. -/
theorem pollack_pomerance_thompson_bound_of_divisorWindow (hwindow : DivisorWindowHypothesis) :
    type_of% @_root_.Erdos955.erdos_955.variants.pollack_pomerance_thompson_bound := by
  intro A ε hε hA
  apply preimage_hasDensity_zero_of_truncated_counts
  intro C hC
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro η hη
  have hthird : 0 < η / 3 := by positivity
  obtain ⟨L, _, K, _, hbad⟩ := exists_cutoffs_card_not_goodFactorizationInput_lt hthird
  obtain ⟨δ, hδ, _, hwin⟩ := hwindow (η / 3) hthird
  let θ := (1 / 2 : ℝ) - δ
  let D (X : ℕ) := ⌊(X : ℝ) ^ θ⌋₊
  let κ := δ / 8
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcount : ∀ᶠ t : ℕ in atTop,
      (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ ((1 / 2 : ℝ) + κ) := by
    filter_upwards [hA, hε.eventually_lt_const hκ, eventually_ge_atTop (1 : ℕ)] with t ht he ht₁
    exact ht.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht₁)
      (add_le_add le_rfl he.le))
  have hsum : max (1 / 2 + κ) 0 + (θ + 3 * κ) < 1 := by
    rw [max_eq_left (by positivity : 0 ≤ 1 / 2 + κ)]
    dsimp [θ, κ]
    linarith
  have hmiddle := eventually_card_truncated_preimage_le_of_divisorGap hC L K D
    (show θ ≤ 1 by dsimp [θ]; linarith) hκ hsum hcount
    (.of_forall fun X => Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) θ)) hthird
  filter_upwards [hbad, hwin, hmiddle, eventually_gt_atTop (0 : ℕ)] with X hbadX hwinX hm hX
  have hrejected :
      ((Ioc 0 X).filter fun n => ¬(GoodFactorizationInput L K n ∧ DivisorGap X (D X) n)).card ≤
        ((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n).card +
          ((Ioc 0 X).filter fun n => ∃ d : ℕ, d ∣ n ∧ D X < d ∧ d ≤ X.sqrt).card := by
    simp_rw [not_and_or, not_divisorGap_iff, filter_or]
    exact card_union_le ..
  have hbound := (Nat.cast_le (α := ℝ)).mpr hrejected
  rw [Nat.cast_add] at hbound
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hX : 0 < (X : ℝ))).2 (hm.trans_lt ?_)
  linarith only [hbound, hbadX, hwinX]

end ErdosSwarm.Erdos955
