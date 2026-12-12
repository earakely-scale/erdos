import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap93.TransferBudget

/-!
# E1′ at the even radii `R = n/240`, `n ≥ 300` (Erdős #530, 0.9295 row)

Gap93's `transfer_budget` (slope2 Lemma 3) at the lengths of the four-fifths row. Its proof
only uses `0 < R`, so it is copied here with `300 ≤ n` and `2 ∣ n` in place of `288 ≤ n` and
`8 ∣ n`. The lemmas E1a–E1d are Gap93's `TransferBudgetProof`, used unchanged.
-/

namespace ErdosSwarm.Erdos530Gap9295

open Finset
open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap94 (Matched)
open ErdosSwarm.Erdos530Gap93 (W budgetLHS excess)
open ErdosSwarm.Erdos530Gap93.TransferBudgetProof

/-- E1′. slope2 Lemma 3 at the even radii `R = n/240`, `n ≥ 300`. -/
theorem transfer_budget : TransferBudget := by
  classical
  intro M n S B A g hM hn _h2
  dsimp only
  intro hS hB hdisj hm
  set R := (n : ℝ) / 240 with hRdef
  have hR : 0 < R := by
    have : (300 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hRdef]; positivity
  let D := A.image gap
  let φ (d : ℕ) := W (R / M * d)
  have hφ0 : φ 0 = W 0 := by simp [φ]
  have hpeak d : φ d ≤ φ 0 := by rw [hφ0]; exact W_le_peak _
  have hD : D ⊆ Icc 1 M := by
    rintro d hd
    obtain ⟨⟨x, a⟩, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hx, ha⟩ := mem_product.mp (hm.1 hp)
    have hne : x ≠ a := fun e => disjoint_left.mp hdisj (e ▸ hx) ha
    have hxM := (mem_Icc.mp (hB hx)).2
    have haM := (mem_Icc.mp (hS ha)).2
    exact mem_Icc.mpr ⟨Nat.dist_pos_of_ne hne, by dsimp [gap, Nat.dist]; omega⟩
  have havoid (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) : Nat.dist a b ∉ D := by
    rintro hd
    obtain ⟨p, hp, he⟩ := mem_image.mp hd
    apply hm.2.1 p hp a ha b hb
    simpa only [natAbs_sub_eq_dist] using he.symm
  have hs := seed_budget hS hD havoid φ (fun _ => W_nonneg _) hpeak
  have hgood : ∑ p ∈ A, incScore M R g p ≤ 2 * ∑ d ∈ D, φ d := by
    rw [← sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem gap hp) (incScore M R g),
      mul_sum]
    exact sum_le_sum fun d _ => fiber_score_le hB hdisj hm d
  have hbad : ∑ p ∈ (B ×ˢ S) \ A, incScore M R g p ≤
      ((B ×ˢ S) \ A).card * (2 * φ 0) := by
    calc
      _ ≤ ∑ _p ∈ (B ×ˢ S) \ A, 2 * φ 0 :=
        sum_le_sum fun p _ => (incScore_le M R g p).trans
          (mul_le_mul_of_nonneg_left (hpeak (gap p)) (by norm_num))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hgrid : 2 * ∑ d ∈ Icc 1 M, φ d ≤ (M : ℝ) / R := calc
    _ ≤ 2 * (1 / (2 * (R / M))) :=
      mul_le_mul_of_nonneg_left (W_sum_le (div_pos hR hMr) M) (by norm_num)
    _ = _ := by field_simp
  have hraw : (∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b)) + ∑ p ∈ B ×ˢ S, incScore M R g p ≤
      M / R + W 0 * (S.card + 2 * excess M S + 2 * (((B ×ˢ S) \ A).card : ℝ)) := by
    rw [← sum_sdiff hm.1]
    rw [hφ0] at hs hbad
    linarith only [hs, hgood, hbad, hgrid]
  have hsq : (R / m M) ^ 2 = R ^ 2 / M := by rw [div_pow, Real.sq_sqrt hMr.le]
  have hlhs : budgetLHS M R S B g =
      (R / m M) ^ 2 * ((∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b)) + ∑ p ∈ B ×ˢ S, incScore M R g p) := by
    simp only [budgetLHS, kernel_point W W_even, sum_product, incScore, φ]
  rw [hlhs]
  calc _ ≤ (R / m M) ^ 2 * (M / R + W 0 * (S.card + 2 * excess M S +
        2 * (((B ×ˢ S) \ A).card : ℝ))) := mul_le_mul_of_nonneg_left hraw (sq_nonneg _)
    _ = _ := by
      rw [hsq]
      field_simp

end ErdosSwarm.Erdos530Gap9295
