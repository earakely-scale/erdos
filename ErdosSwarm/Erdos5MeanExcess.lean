import ErdosSwarm.Erdos5MulWindowMeanLower
import ErdosSwarm.Erdos5SmallGapLowerDensity

/-!
# Positive mean excess for normalized prime gaps

The small-gap lower density and the sieve bound give a constant `c > 0` such that
the gaps below one contribute a total deficit of at least `c N` in every long prefix.
At a prefix of mean at least `1 - c / 4`, the excess above `1 + c / 4` therefore totals
at least `c N / 2`. The lower-mean window theorem supplies such a prefix in every
large multiplicative window. The excess sum increases with the prefix length.
-/

open Filter Finset
open _root_.Erdos5 (normalizedGap)
open scoped Classical

namespace ErdosSwarm.Erdos5

/-- Every gap in `(0, 1)` either contributes a deficit of at least `d` or belongs to
the narrow interval `(1 - d, 1)`. -/
private theorem smallGap_count_le_deficit_add_band (N : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    (((range N).filter fun n => normalizedGap n ∈ Set.Ioo 0 1).card : ℝ) * d ≤
      (∑ n ∈ range N, max (1 - normalizedGap n) 0) +
        (((range N).filter fun n => normalizedGap n ∈ Set.Ioo (1 - d) 1).card : ℝ) * d := by
  have step (n : ℕ) :
      (if normalizedGap n ∈ Set.Ioo 0 1 then d else 0) ≤ max (1 - normalizedGap n) 0 +
        (if normalizedGap n ∈ Set.Ioo (1 - d) 1 then d else 0) := by
    by_cases hs : normalizedGap n ∈ Set.Ioo 0 1
    · rw [if_pos hs]
      by_cases hb : normalizedGap n ∈ Set.Ioo (1 - d) 1
      · rw [if_pos hb]
        linarith [le_max_right (1 - normalizedGap n) 0]
      · rw [if_neg hb, add_zero]
        have hle : normalizedGap n ≤ 1 - d := le_of_not_gt fun h => hb ⟨h, hs.2⟩
        exact (by linarith : d ≤ 1 - normalizedGap n).trans (le_max_left _ _)
    · rw [if_neg hs]
      exact add_nonneg (le_max_right _ _) (ite_nonneg hd le_rfl)
  simpa only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := range N) fun n _ => step n)

private theorem exists_linear_deficit :
    ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop, c * N ≤ ∑ n ∈ range N, max (1 - normalizedGap n) 0 := by
  obtain ⟨q, hq, hcount⟩ := exists_pos_eventually_mul_lt_card_smallGap
  obtain ⟨K, hK⟩ := exists_sieveBound
  let d : ℝ := q / (4 * ((K : ℝ) + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hKd : (K : ℝ) * d ≤ q / 4 := calc
    (K : ℝ) * d ≤ (K + 1 : ℝ) * d := mul_le_mul_of_nonneg_right (by linarith) hd.le
    _ = q / 4 := by dsimp [d]; field_simp
  have hband : ∀ᶠ N : ℕ in atTop,
      {n : ℕ | normalizedGap n ∈ Set.Ioo (1 - d) 1}.partialDensity Set.univ N ≤ q / 2 := by
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [hK (1 - d) 1 (by linarith) (q / 4) (by positivity)] with N hN
    rw [← empiricalGapLaw_real_eq_partialDensity N measurableSet_Ioo]
    exact hN.trans (by linarith)
  refine ⟨q / 2 * d, by positivity, ?_⟩
  filter_upwards [hcount, hband, eventually_gt_atTop 0] with N hN hb hpos
  rw [partialDensity_univ_eq, div_le_iff₀ (by exact_mod_cast hpos)] at hb
  have hb' : (((range N).filter fun n => normalizedGap n ∈ Set.Ioo (1 - d) 1).card : ℝ) ≤
      q / 2 * N := by simpa only [Set.mem_ofPred_eq] using hb
  linarith [smallGap_count_le_deficit_add_band N hd.le,
    mul_le_mul_of_nonneg_right hb' hd.le, mul_le_mul_of_nonneg_right hN.le hd.le]

/-- An increasing function with a linear lower bound somewhere in every sufficiently
large multiplicative window has a linear lower bound at every sufficiently large index. -/
private theorem linear_bound_of_window {F : ℕ → ℝ} (hm : Monotone F) {D : ℕ} (hD : 0 < D)
    {q : ℝ} (hq : 0 < q)
    (hw : ∀ᶠ X : ℕ in atTop, ∃ M ∈ Finset.Icc X (D * X), q * M ≤ F M) :
    ∀ᶠ N : ℕ in atTop, q / (2 * D) * N ≤ F N := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop (D * (X₀ + 1))] with N hN
  have hX : X₀ + 1 ≤ N / D := (Nat.le_div_iff_mul_le hD).2 (by simpa [mul_comm] using hN)
  obtain ⟨M, hM, hqM⟩ := hX₀ (N / D) (by omega)
  obtain ⟨hXM, hMN⟩ := Finset.mem_Icc.mp hM
  have hsize : N ≤ 2 * D * M := calc
    N ≤ D * (N / D + 1) := (Nat.lt_mul_div_succ N hD).le
    _ ≤ D * (M + M) := Nat.mul_le_mul_left D (by omega)
    _ = 2 * D * M := by ring
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  calc
    q / (2 * D) * N ≤ q / (2 * D) * (2 * D * M) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hsize) (by positivity)
    _ = q * M := by field_simp
    _ ≤ F M := hqM
    _ ≤ F N := hm (hMN.trans (Nat.mul_div_le N D))

/-- For some cutoff strictly greater than one, the sum of the excesses above that cutoff
is at least a positive constant times the prefix length at every sufficiently large prefix. -/
theorem exists_pos_eventually_mul_le_sum_gapExcess :
    ∃ σ > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      θ * N ≤ ∑ n ∈ range N, max (normalizedGap n - (1 + σ)) 0 := by
  obtain ⟨c, hc, hdef⟩ := exists_linear_deficit
  let σ := c / 4
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨D, hD, hwin⟩ := exists_mul_window_le_normalizedGapMean hσ
  let F (N : ℕ) := ∑ n ∈ range N, max (normalizedGap n - (1 + σ)) 0
  have hmono : Monotone F := fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) fun _ _ _ => le_max_right _ _
  have hpoint (x : ℝ) : x + max (1 - x) 0 ≤ (1 + σ) + max (x - (1 + σ)) 0 := by
    rcases le_total x 1 with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      linarith [le_max_right (x - (1 + σ)) 0]
    · rw [max_eq_right (sub_nonpos.mpr h)]
      linarith [le_max_left (x - (1 + σ)) 0]
  have hgood : ∀ᶠ X : ℕ in atTop, ∃ M ∈ Finset.Icc X (D * X), c / 2 * M ≤ F M := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hdef
    filter_upwards [hwin, eventually_ge_atTop (M₀ + 1)] with X hX hlarge
    obtain ⟨M, hM, hmean⟩ := hX
    have hXM := (Finset.mem_Icc.mp hM).1
    have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    rw [normalizedGapMean, le_div_iff₀ hpos] at hmean
    have hsum := sum_le_sum (s := range M) fun n _ => hpoint (normalizedGap n)
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
    refine ⟨M, hM, ?_⟩
    dsimp only [F]
    dsimp only [σ] at hsum hmean ⊢
    linarith [hM₀ M (by omega)]
  refine ⟨σ, hσ, (c / 2) / (2 * D), by positivity, ?_⟩
  exact linear_bound_of_window hmono (by omega) (half_pos hc) hgood

end ErdosSwarm.Erdos5
