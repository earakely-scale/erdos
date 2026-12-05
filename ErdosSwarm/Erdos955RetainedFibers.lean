import ErdosSwarm.Erdos955DivisorWindowBound

/-!
# A uniform bound for the retained aliquot fibres

After removing at most `η X` positive inputs up to `X`, every fibre of the
aliquot sum has size at most `X ^ (1/2 - δ)` for a fixed `δ > 0` depending
on `η`. The exceptional inputs are exactly those failing the coprime
factorization conditions or having a divisor in the selected window.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)
open scoped Classical

/-- One exceptional set works simultaneously for all natural outputs, at each
sufficiently large cutoff. Both the saving and the cutoff depend only on the tolerance. -/
theorem exists_exceptional_card_aliquot_fibers_le {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ X : ℕ in atTop,
      ∃ E ⊆ Ioc 0 X, (E.card : ℝ) ≤ η * X ∧ ∀ a : ℕ,
        (((Ioc 0 X \ E).filter fun n => s n = a).card : ℝ) ≤ (X : ℝ) ^ (1 / 2 - δ) := by
  obtain ⟨L, _, K, _, hbad⟩ := exists_cutoffs_card_not_goodFactorizationInput_lt (half_pos hη)
  obtain ⟨t, ht, htHalf, hwin⟩ := divisorWindowHypothesis (η / 2) (half_pos hη)
  let θ := (1 / 2 : ℝ) - t
  let κ := t / 8
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨M, _, hfiber⟩ := exists_divisorGap_fiber_le_rpow L K hκ
  have hM := ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
  refine ⟨t / 2, half_pos ht, by linarith, ?_⟩
  filter_upwards [hbad, hwin, hM, eventually_ge_atTop (L ^ 2), eventually_gt_atTop (0 : ℕ)]
    with X hbadX hwinX hMX hLX hX
  let D := ⌊(X : ℝ) ^ θ⌋₊
  let E := (Ioc 0 X).filter fun n => ¬(GoodFactorizationInput L K n ∧ DivisorGap X D n)
  refine ⟨E, filter_subset .., ?_, fun a => ?_⟩
  · have hcard : E.card ≤ ((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n).card +
        ((Ioc 0 X).filter fun n => ∃ d : ℕ, d ∣ n ∧ D < d ∧ d ≤ X.sqrt).card := by
      dsimp only [E]
      simp_rw [not_and_or, not_divisorGap_iff, filter_or]
      exact card_union_le ..
    have hsum := (Nat.cast_le (α := ℝ)).mpr hcard
    rw [Nat.cast_add] at hsum
    change (((Ioc 0 X).filter fun n => ∃ d : ℕ, d ∣ n ∧ D < d ∧ d ≤ X.sqrt).card : ℝ) ≤
      η / 2 * X at hwinX
    linarith
  · have hkeep : ((Ioc 0 X \ E).filter fun n => s n = a) =
        (Ioc 0 X).filter fun n => GoodFactorizationInput L K n ∧ DivisorGap X D n ∧ s n = a := by
      ext n
      simp only [E, mem_filter, Finset.mem_sdiff]
      tauto
    rw [hkeep]
    calc
      _ ≤ M * (X : ℝ) ^ (θ + 3 * κ) :=
        hfiber X D θ hX hLX (by dsimp [θ]; linarith)
          (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) θ)) a
      _ ≤ (X : ℝ) ^ κ * (X : ℝ) ^ (θ + 3 * κ) :=
        mul_le_mul_of_nonneg_right hMX (by positivity)
      _ = (X : ℝ) ^ (1 / 2 - t / 2) := by
        rw [← Real.rpow_add (Nat.cast_pos.mpr hX)]
        congr 1
        dsimp [θ, κ]
        ring

end ErdosSwarm.Erdos955
