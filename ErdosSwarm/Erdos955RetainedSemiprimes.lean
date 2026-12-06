import ErdosSwarm.Erdos955RetainedCollisions
import ErdosSwarm.Erdos955SemiprimeCollisions

/-!
# Distinct-prime products retained under an aliquot collision bound

The products of two distinct primes through `T` have at most `2T` different
aliquot sums. If the full collision count on a finite set `U` is at most
`C T²`, Cauchy–Schwarz bounds the square of the number of retained products
by `2 C T³`. The squared number of available products grows faster than
any constant multiple of `T³`, so the retained fraction tends to zero.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Topology

/-- The full collision count controls the products in any retained set. -/
theorem card_inter_distinctPrimeProducts_sq_le (U : Finset ℕ) (T : ℕ) :
    (U ∩ distinctPrimeProducts T).card ^ 2 ≤ 2 * T * aliquotCollisionCount U := by
  let B := Ioc 1 (2 * T + 1)
  have hsub : U ∩ distinctPrimeProducts T ⊆ U.filter (fun n => s n ∈ B) := by
    intro n hn
    obtain ⟨hnU, hnS⟩ := mem_inter.mp hn
    exact mem_filter.mpr ⟨hnU, (bounds_of_mem_distinctPrimeProducts hnS).2⟩
  calc
    _ ≤ (U.filter fun n => s n ∈ B).card ^ 2 := Nat.pow_le_pow_left (card_le_card hsub) 2
    _ ≤ B.card * aliquotCollisionCount U := card_preimage_sq_le_card_mul_aliquotCollisionCount U B
    _ = _ := by simp [B]

/-- A cutoff depending only on `C` and `ε` works for every retained set
whose full collision count at that cutoff is at most `C T²`. -/
theorem eventually_card_inter_distinctPrimeProducts_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ U : Finset ℕ, (aliquotCollisionCount U : ℝ) ≤ C * (T : ℝ) ^ 2 →
      ((U ∩ distinctPrimeProducts T).card : ℝ) ≤ ε * (distinctPrimeProducts T).card := by
  filter_upwards [eventually_mul_cube_le_primePairs_sq (K := 2 * C / ε ^ 2) (by positivity)]
    with T hgrowth
  intro U hQ
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
  calc
    _ ≤ (2 * (T : ℝ)) * aliquotCollisionCount U := by
      exact_mod_cast card_inter_distinctPrimeProducts_sq_le U T
    _ ≤ (2 * (T : ℝ)) * (C * (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = (2 * C / ε ^ 2 * (T : ℝ) ^ 3) * ε ^ 2 := by
      rw [mul_right_comm (2 * C / ε ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ hε.ne')]
      ring
    _ ≤ (T.primeCounting.choose 2 : ℝ) ^ 2 * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hgrowth (sq_nonneg _)
    _ = _ := by rw [card_distinctPrimeProducts, mul_pow, mul_comm]

/-- For any family with an eventual collision bound, the fraction of all
distinct-prime products retained by the family tends to zero. -/
theorem tendsto_card_inter_distinctPrimeProducts_div (U : ℕ → Finset ℕ) {C : ℝ} (hC : 0 < C)
    (hQ : ∀ᶠ T : ℕ in atTop, (aliquotCollisionCount (U T) : ℝ) ≤ C * (T : ℝ) ^ 2) :
    Tendsto (fun T : ℕ => ((U T ∩ distinctPrimeProducts T).card : ℝ) /
      (distinctPrimeProducts T).card) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun T => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  filter_upwards [eventually_card_inter_distinctPrimeProducts_le hC (half_pos hε), hQ]
    with T hT hQT
  exact (div_le_of_le_mul₀ (Nat.cast_nonneg _) (half_pos hε).le
    (hT (U T) hQT)).trans_lt (half_lt_self hε)

end ErdosSwarm.Erdos955
