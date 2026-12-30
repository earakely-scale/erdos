import ErdosSwarm.Erdos30MinLength
import ErdosSwarm.Erdos30SingerGap
import ErdosSwarm.Erdos30Turan

/-!
# Erdős Problem 30: explicit bounds for shortest Golomb rulers

`minLength k` is the least `N` such that `[1, N]` contains a Sidon set with `k` elements. The
bounds for `h` proved in `Erdos30Turan.lean` and `Erdos30SingerGap.lean` are translated here into

* `k ^ 2 - 2 * k * √k - k ≤ minLength k` for every `k`;
* `minLength k ≤ k ^ 2 - c * k` for infinitely many `k`, for each `c < 5 / 2`.

These are the known bounds for `h` in another form: neither improves the bounds for `h`.
-/

namespace ErdosSwarm.Erdos30

open Filter

local notation "h" => _root_.Erdos30.h

/-- If `[1, N]` contains a Sidon set with `k` elements, then `N ≥ k ^ 2 - 2 * k * √k - k`. -/
theorem sq_sub_le_minLength (k : ℕ) :
    (k : ℝ) ^ 2 - 2 * k * Real.sqrt k - k ≤ minLength k := by
  obtain hk | hk := Nat.lt_or_ge k 3
  · have h1 : (0 : ℝ) ≤ minLength k := Nat.cast_nonneg _
    have h2 : (k : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hk
    have h3 : (k : ℝ) ≤ k * Real.sqrt k := by
      obtain rfl | hk0 := Nat.eq_zero_or_pos k
      · simp
      · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
          (Real.one_le_sqrt.2 (by exact_mod_cast hk0))
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have hN : 1 ≤ minLength k := by
      have := (minLength_le_iff.1 (le_refl (minLength k))).trans (h_le_self _)
      omega
    obtain ⟨A, hA, hS, hcard⟩ := exists_eq_h (minLength k)
    have hb := card_le_sqrt_add_quarter_of_pos hN hA hS
    have hq : ((minLength k : ℕ) : ℝ) ^ (4⁻¹ : ℝ) = Real.sqrt (Real.sqrt (minLength k)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hcard, h_minLength, hq] at hb
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (minLength k))
    have hs0 := Real.sqrt_nonneg (minLength k : ℝ)
    set s := Real.sqrt (minLength k : ℝ)
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    have ht0 := Real.sqrt_nonneg (k : ℝ)
    obtain hsk | hsk := le_total (k : ℝ) s
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht0]
    · have hle := Real.sqrt_le_sqrt hsk
      set t := Real.sqrt (k : ℝ)
      have ht1 : t + 1 ≤ k := by nlinarith
      have h1 : (k : ℝ) - t - 1 ≤ s := by linarith
      have h2 := pow_le_pow_left₀ (by linarith) h1 2
      nlinarith

/-- For each `c < 5 / 2` there are infinitely many `k` such that `[1, N]` with some
`N ≤ k ^ 2 - c * k` contains a Sidon set with `k` elements. -/
theorem frequently_minLength_le_sq_sub {c : ℝ} (hc : c < 5 / 2) :
    ∃ᶠ k : ℕ in atTop, (minLength k : ℝ) ≤ (k : ℝ) ^ 2 - c * k := by
  obtain ⟨d, hd1, hd2⟩ := exists_between (show c / 2 < 5 / 4 by linarith)
  have hpos : 0 < 2 * d - c := by linarith
  have hlarge : ∀ᶠ N : ℕ in atTop, d ^ 2 / (2 * d - c) ≤ (h N : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_h_atTop).eventually_ge_atTop _
  refine tendsto_h_atTop.frequently
    (((frequently_sqrt_add_lt_h_of_lt_five_quarters d hd2).and_eventually hlarge).mono ?_)
  rintro N ⟨h1, h2⟩
  rw [div_le_iff₀ hpos] at h2
  have h3 : (minLength (h N) : ℝ) ≤ N := Nat.cast_le.2 (minLength_le_iff.2 le_rfl)
  have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg (N : ℝ)) (show Real.sqrt N ≤ h N - d by linarith) 2
  nlinarith

end ErdosSwarm.Erdos30
