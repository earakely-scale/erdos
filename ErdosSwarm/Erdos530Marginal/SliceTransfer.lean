import ErdosSwarm.Erdos530Marginal.SliceMean
import ErdosSwarm.Erdos530Marginal.ThresholdBound

/-!
# From Bernoulli sampling to uniform sampling for Erdős #530

For §5 of `upper-flat-components/NOTES.md`, apply the increasing estimate to
the indicator of a large Sidon subset and the decreasing one to a lower tail.
The affine weights below are positive only on the useful side of the target
size. Their expectations use just the expected sample size. Both losses stay
bounded if the two retention probabilities straddle the target density with
fixed positive slack.
-/

namespace ErdosSwarm.Erdos530Marginal
open Finset

/-- Grouping by cardinality replaces the statistic by its mean at that size. -/
theorem bern_sliceMean (U : Finset ℕ) (b : ℝ) (f : Finset ℕ → ℝ) :
    bern U b (fun S => sliceMean U S.card f) = bern U b f := by
  have hm : ∀ S ∈ U.powerset, S.card ∈ range (U.card + 1) :=
    fun S hS => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hS)))
  unfold bern
  rw [← sum_fiberwise_of_maps_to (g := card) hm, ← sum_fiberwise_of_maps_to (g := card) hm]
  refine sum_congr rfl fun k hk => ?_
  rw [← powersetCard_eq_filter]
  have he (g : ℕ → Finset ℕ → ℝ) :
      (∑ S ∈ U.powersetCard k, b ^ S.card * (1 - b) ^ (U.card - S.card) * g S.card S) =
      b ^ k * (1 - b) ^ (U.card - k) * ∑ S ∈ U.powersetCard k, g k S := by
    rw [mul_sum]
    exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
  rw [he (fun j _ => sliceMean U j f), he (fun _ S => f S), sum_const, nsmul_eq_mul,
    card_powersetCard, sliceMean]
  have hpos : (0 : ℝ) < U.card.choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [mul_div_cancel₀ _ hpos.ne']

variable {U : Finset ℕ} {n : ℕ} {b : ℝ} {f : Finset ℕ → ℝ}

private theorem slice_nonneg (hf : ∀ S ⊆ U, 0 ≤ f S) (k : ℕ) :
    0 ≤ sliceMean U k f :=
  div_nonneg (sum_nonneg fun S hS => hf S (mem_powersetCard.mp hS).1) (by positivity)

private theorem affine_transfer (hb : 0 ≤ b) (hb' : b ≤ 1) (a c d : ℝ)
    (h : ∀ k ≤ U.card, (a * (k : ℝ) + c) * sliceMean U n f ≤ d * sliceMean U k f) :
    (a * (b * U.card) + c) * sliceMean U n f ≤ d * bern U b f := by
  have hc : bern U b (fun S => (S.card : ℝ)) = b * U.card := by
    simpa using bern_sum_mem U b (fun _ => 1)
  have he : bern U b (fun S => a * (S.card : ℝ) + c) = a * (b * U.card) + c := by
    rw [bern_add, bern_const_mul, bern_const, hc]
  rw [mul_comm _ (sliceMean U n f), ← he, ← bern_const_mul, ← bern_sliceMean U b f,
    ← bern_const_mul]
  exact bern_mono U hb hb' fun S hS => by rw [mul_comm]; exact h _ (card_le_card hS)

/-- Upper tails at fixed size from increasing Bernoulli statistics. -/
theorem sliceMean_le_bern_increasing (hn : n ≤ U.card) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hf : ∀ S ⊆ U, 0 ≤ f S) (hm : ∀ S T, S ⊆ T → T ⊆ U → f S ≤ f T) :
    (b * U.card - n + 1) * sliceMean U n f ≤ ((U.card : ℝ) - n + 1) * bern U b f := by
  rw [show b * U.card - n + 1 = 1 * (b * U.card) + (1 - n) by ring]
  refine affine_transfer hb hb' _ _ _ fun k hk => ?_
  have hkn : (k : ℝ) ≤ U.card := by exact_mod_cast hk
  have hnn : (n : ℝ) ≤ U.card := by exact_mod_cast hn
  rcases le_or_gt n k with h | h
  · exact mul_le_mul (by linarith) (sliceMean_mono h hk hm) (slice_nonneg hf _) (by linarith)
  · have hl : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (slice_nonneg hf _)).trans
      (mul_nonneg (by linarith) (slice_nonneg hf _))

/-- Lower tails at fixed size from decreasing Bernoulli statistics. -/
theorem sliceMean_le_bern_decreasing (hn : n ≤ U.card) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hf : ∀ S ⊆ U, 0 ≤ f S) (hm : ∀ S T, S ⊆ T → T ⊆ U → f T ≤ f S) :
    ((n : ℝ) + 1 - b * U.card) * sliceMean U n f ≤ ((n : ℝ) + 1) * bern U b f := by
  rw [show (n : ℝ) + 1 - b * U.card = -1 * (b * U.card) + (n + 1) by ring]
  refine affine_transfer hb hb' _ _ _ fun k _ => ?_
  rcases le_or_gt k n with h | h
  · exact mul_le_mul (by linarith [(Nat.cast_nonneg (α := ℝ) k)]) (sliceMean_anti h hn hm)
      (slice_nonneg hf _) (by positivity)
  · have hl : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (slice_nonneg hf _)).trans
      (mul_nonneg (by positivity) (slice_nonneg hf _))

end ErdosSwarm.Erdos530Marginal
