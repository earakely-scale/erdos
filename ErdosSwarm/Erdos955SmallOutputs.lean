import ErdosSwarm.Erdos955AliquotSquares
import ErdosSwarm.Erdos955MaximalFactor

/-!
# Small aliquot sums among inputs up to a cutoff

If a prime `p` divides `n`, its cofactor is at most the aliquot sum `s n`.
For all but an arbitrarily small proportion of inputs, the
factorization sieve supplies such a prime below a fixed bound. This controls
the lower tail of `s n / X` for positive inputs up to `X`. The mean bound
for normalized divisor sums controls the upper tail.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Topology

/-- Scaling the proper divisors of a prime bounds its cofactor by the aliquot sum. -/
theorem le_prime_mul_s_of_dvd {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) : n ≤ p * s n := by
  obtain ⟨k, rfl⟩ := hpn
  apply Nat.mul_le_mul_left
  simpa only [s_prime hp, mul_one, Nat.mul_comm k p] using mul_s_le_s_mul k p

open scoped Classical in
/-- Inputs with output at most `Y` either lie in `(0, L * Y]` or fail the
factorization sieve. Both cutoffs are inclusive. -/
theorem card_small_aliquot_outputs_le (X Y L K : ℕ) :
    ((Ioc 0 X).filter fun n => s n ≤ Y).card ≤ L * Y +
      ((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n).card := by
  have hsub : (Ioc 0 X).filter (fun n => s n ≤ Y) ⊆
      Ioc 0 (L * Y) ∪ ((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n) := by
    intro n hn
    obtain ⟨hnX, hs⟩ := mem_filter.mp hn
    by_cases hg : GoodFactorizationInput L K n
    · obtain ⟨p, hp, hpL, hpn, _⟩ := hg.1
      exact mem_union_left _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hnX).1,
        (le_prime_mul_s_of_dvd hp hpn).trans (Nat.mul_le_mul hpL hs)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnX, hg⟩)
  simpa only [Nat.card_Ioc, Nat.sub_zero] using (card_le_card hsub).trans (card_union_le ..)

/-- A single integer `D`, chosen before the cutoff, puts all but at most
`η * X` of the outputs from `(0, X]` in the interval `(X / D, D * X]`. -/
theorem exists_multiplier_card_aliquot_outside_le {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => D * s n ≤ X ∨ D * X < s n).card : ℝ) ≤ η * X := by
  classical
  obtain ⟨L, _, K, _, hbad⟩ := exists_cutoffs_card_not_goodFactorizationInput_lt (half_pos hη)
  obtain ⟨D, hD⟩ := exists_nat_gt (((L : ℝ) + 2) / (η / 2))
  have hDr : 0 < (D : ℝ) := lt_trans (by positivity) hD
  have hDn : 0 < D := Nat.cast_pos.mp hDr
  have hcoef : ((L : ℝ) + 2) / D ≤ η / 2 := by
    apply (div_le_iff₀ hDr).mpr
    simpa only [mul_comm] using ((div_lt_iff₀ (half_pos hη)).mp hD).le
  refine ⟨D, hDn, ?_⟩
  filter_upwards [hbad] with X hbadX
  let small := (Ioc 0 X).filter fun n => s n ≤ X / D
  let large := (Ioc 0 X).filter fun n => (D : ℝ) * n < s n
  have hcover : (Ioc 0 X).filter (fun n => D * s n ≤ X ∨ D * X < s n) ⊆ small ∪ large := by
    intro n hn
    obtain ⟨hnX, hlo | hhi⟩ := mem_filter.mp hn
    · exact mem_union_left _ (mem_filter.mpr ⟨hnX, (Nat.le_div_iff_mul_le hDn).mpr
        (by simpa only [Nat.mul_comm] using hlo)⟩)
    · apply mem_union_right
      refine mem_filter.mpr ⟨hnX, ?_⟩
      exact_mod_cast (Nat.mul_le_mul_left D (mem_Ioc.mp hnX).2).trans_lt hhi
  have hsmall : (small.card : ℝ) ≤ (L : ℝ) * (↑(X / D : ℕ) : ℝ) +
      ((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n).card := by
    exact_mod_cast card_small_aliquot_outputs_le X (X / D) L K
  have hfloor : (↑(X / D : ℕ) : ℝ) ≤ (X : ℝ) / D := by
    apply (le_div_iff₀ hDr).mpr
    exact_mod_cast Nat.div_mul_le_self X D
  calc
    _ ≤ (small.card : ℝ) + large.card := by
      exact_mod_cast (card_le_card hcover).trans (card_union_le ..)
    _ ≤ (L : ℝ) * (X / (D : ℝ)) + η / 2 * X + 2 * X / D :=
      add_le_add (hsmall.trans (add_le_add (mul_le_mul_of_nonneg_left hfloor
        (Nat.cast_nonneg L)) hbadX.le)) (card_tail_le X hDr)
    _ = ((L : ℝ) + 2) / D * X + η / 2 * X := by ring
    _ ≤ η / 2 * X + η / 2 * X := add_le_add
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg X)) le_rfl
    _ = η * X := by ring

/-- A sublinear moving upper bound on the output catches a vanishing proportion
of the inputs. The cutoff function can oscillate. -/
theorem tendsto_card_small_aliquot_outputs_div (Y : ℕ → ℕ)
    (hY : Tendsto (fun X : ℕ => (Y X : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (((Ioc 0 X).filter fun n => s n ≤ Y X).card : ℝ) / X)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro η hη
  obtain ⟨D, hD, hbound⟩ := exists_multiplier_card_aliquot_outside_le (half_pos hη)
  have hDr := (Nat.cast_pos (α := ℝ)).mpr hD
  filter_upwards [hbound, hY.eventually_lt_const (one_div_pos.mpr hDr),
    eventually_gt_atTop (0 : ℕ)] with X hboundX hYX hX
  have hXr := (Nat.cast_pos (α := ℝ)).mpr hX
  have hDY : D * Y X ≤ X := by
    have h := ((div_lt_div_iff₀ hXr hDr).mp hYX).le
    exact_mod_cast (by simpa only [one_mul, mul_comm (Y X : ℝ)] using h :
      (D : ℝ) * Y X ≤ X)
  have hsub := card_le_card (monotone_filter_right (Ioc 0 X)
    (p := fun n => s n ≤ Y X) (q := fun n => D * s n ≤ X ∨ D * X < s n)
    fun n _ hn => Or.inl ((Nat.mul_le_mul_left D hn).trans hDY))
  exact ((div_le_iff₀ hXr).mpr ((Nat.cast_le.mpr hsub).trans hboundX)).trans_lt (half_lt_self hη)

end ErdosSwarm.Erdos955
