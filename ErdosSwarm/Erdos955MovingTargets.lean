import ErdosSwarm.Erdos955RetainedFibers

/-!
# Moving targets for the aliquot sum

For every tolerance `η > 0`, some `κ > 0` makes the preimage of every finite
target of size at most `X ^ (1/2 + κ)` contain at most `η X` positive inputs
up to `X`, for all sufficiently large `X`. The target can change with `X`,
and its elements can be arbitrarily large.

Consequently, targets of size at most `X ^ (1/2 + o(1))` catch `o(X)` inputs.
Taking the target to be the outputs with large full fibres bounds the number
of inputs belonging to those fibres.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)
open scoped Topology

/-- The number of positive inputs up to and including `X` with aliquot sum `a`. -/
def aliquotFiberCard (X a : ℕ) : ℕ :=
  ((Ioc 0 X).filter fun n => s n = a).card

/-- Count the exceptional inputs once and sum the retained fibres over the target. -/
private theorem card_preimage_le_of_exceptional {S E : Finset ℕ} (hE : E ⊆ S)
    (B : Finset ℕ) {u : ℝ}
    (hfiber : ∀ a : ℕ, (((S \ E).filter fun n => s n = a).card : ℝ) ≤ u) :
    ((S.filter fun n => s n ∈ B).card : ℝ) ≤ E.card + (B.card : ℝ) * u := by
  have hsplit : (S.filter fun n => s n ∈ B).card ≤
      E.card + ((S \ E).filter fun n => s n ∈ B).card := by
    calc
      _ = ((E.filter fun n => s n ∈ B) ∪ ((S \ E).filter fun n => s n ∈ B)).card := by
        rw [← filter_union, union_sdiff_of_subset hE]
      _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_right (card_filter_le ..) _)
  have hretained : (((S \ E).filter fun n => s n ∈ B).card : ℝ) ≤ (B.card : ℝ) * u := by
    rw [← sum_card_fiberwise_eq_card_filter (S \ E) B s, Nat.cast_sum]
    simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := B) fun a _ => hfiber a)
  calc
    _ ≤ (E.card : ℝ) + ((S \ E).filter fun n => s n ∈ B).card := by exact_mod_cast hsplit
    _ ≤ _ := add_le_add le_rfl hretained

/-- A positive exponent gain works simultaneously for every finite target at a given
cutoff. The gain and the lower bound on the cutoff depend only on the tolerance. -/
theorem exists_exponent_card_aliquot_preimage_le {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 2 ∧ ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ,
      (B.card : ℝ) ≤ (X : ℝ) ^ (1 / 2 + κ) →
        (((Ioc 0 X).filter fun n => s n ∈ B).card : ℝ) ≤ η * X := by
  obtain ⟨δ, hδ, hδhalf, hex⟩ := exists_exceptional_card_aliquot_fibers_le (half_pos hη)
  have hdecay : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop
  refine ⟨δ / 2, half_pos hδ, by linarith, ?_⟩
  filter_upwards [hex, hdecay.eventually_lt_const (half_pos hη), eventually_gt_atTop (0 : ℕ)]
    with X hexX hsmall hX
  obtain ⟨E, hEI, hE, hfiber⟩ := hexX
  intro B hB
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hprod : (X : ℝ) ^ (1 / 2 + δ / 2) * (X : ℝ) ^ (1 / 2 - δ) =
      (X : ℝ) ^ (-(δ / 2)) * X := by
    rw [← Real.rpow_add hx, show 1 / 2 + δ / 2 + (1 / 2 - δ) = -(δ / 2) + 1 by ring,
      Real.rpow_add hx, Real.rpow_one]
  calc
    _ ≤ (E.card : ℝ) + (B.card : ℝ) * (X : ℝ) ^ (1 / 2 - δ) :=
      card_preimage_le_of_exceptional hEI B hfiber
    _ ≤ η / 2 * X + (X : ℝ) ^ (1 / 2 + δ / 2) * (X : ℝ) ^ (1 / 2 - δ) :=
      add_le_add hE (mul_le_mul_of_nonneg_right hB (by positivity))
    _ ≤ η / 2 * X + η / 2 * X := by
      rw [hprod]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall.le hx.le)
    _ = _ := by ring

/-- Moving finite targets with a vanishing excess exponent catch a vanishing
proportion of the positive inputs up to `X`. -/
theorem tendsto_card_aliquot_preimage_div (B : ℕ → Finset ℕ) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hB : ∀ᶠ X : ℕ in atTop, ((B X).card : ℝ) ≤ (X : ℝ) ^ (1 / 2 + ε X)) :
    Tendsto (fun X : ℕ => (((Ioc 0 X).filter fun n => s n ∈ B X).card : ℝ) / X)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro η hη
  obtain ⟨κ, hκ, _, hbound⟩ := exists_exponent_card_aliquot_preimage_le (half_pos hη)
  filter_upwards [hbound, hB, hε.eventually_lt_const hκ, eventually_gt_atTop (0 : ℕ)]
    with X hboundX hBX hεX hX
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hsize := hBX.trans (Real.rpow_le_rpow_of_exponent_le hx (add_le_add le_rfl hεX.le))
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hX : 0 < (X : ℝ))).mpr
    (hboundX (B X) hsize)).trans_lt (half_lt_self hη)

open scoped Classical in
/-- For each tolerance, few inputs have an aliquot sum whose full fibre exceeds
`X ^ (1/2 - κ)`. Every input in a heavy fibre contributes to the count. -/
theorem exists_exponent_card_heavy_aliquot_inputs_le {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 2 ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n =>
        (X : ℝ) ^ (1 / 2 - κ) < (aliquotFiberCard X (s n) : ℝ)).card : ℝ) ≤ η * X := by
  obtain ⟨κ, hκ, hκhalf, hbound⟩ := exists_exponent_card_aliquot_preimage_le hη
  refine ⟨κ, hκ, hκhalf, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℕ)] with X hboundX hX
  let T := (X : ℝ) ^ (1 / 2 - κ)
  let B := ((Ioc 0 X).image s).filter fun a => T < (aliquotFiberCard X a : ℝ)
  have hmass : (B.card : ℝ) * T ≤ X := calc
    _ = ∑ _ ∈ B, T := by simp
    _ ≤ ∑ a ∈ B, (aliquotFiberCard X a : ℝ) := sum_le_sum fun a ha => (mem_filter.mp ha).2.le
    _ ≤ ∑ a ∈ (Ioc 0 X).image s, (aliquotFiberCard X a : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.cast_nonneg _
    _ = (X : ℝ) := by
      rw [← Nat.cast_sum]
      apply congrArg (Nat.cast : ℕ → ℝ)
      simpa only [Nat.card_Ioc, Nat.sub_zero, aliquotFiberCard] using
        (card_eq_sum_card_image s (Ioc 0 X)).symm
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hsize : (B.card : ℝ) ≤ (X : ℝ) ^ (1 / 2 + κ) := calc
    _ ≤ (X : ℝ) / T := (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr hmass
    _ = _ := by
      rw [show (1 / 2 : ℝ) + κ = 1 - (1 / 2 - κ) by ring, Real.rpow_sub hx, Real.rpow_one]
  have hset : ((Ioc 0 X).filter fun n => T < (aliquotFiberCard X (s n) : ℝ)) =
      (Ioc 0 X).filter fun n => s n ∈ B :=
    filter_congr fun n hn => by simp [B, mem_image_of_mem s hn]
  simpa only [← hset] using hboundX B hsize

end ErdosSwarm.Erdos955
