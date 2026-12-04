import ErdosSwarm.Erdos627Binomial

/-!
# Uniform Ramsey and colouring parameters for Erdős problem 627

Write `L = log₂ n`. Rounding `L² / (C k)` up to `t` gives
`n / t ≤ C k n / L²` and `k (t - 1) ≤ L² / C`. Thus a Ramsey threshold
bounded by `A 2 ^ (c √(k (t-1)))` contributes at most `A n ^ (c / √C)`.
The binomial estimate uses `A = 1`, `c = 2` and `C = 4 + ε / 2`.
-/

namespace ErdosSwarm.Erdos627

open Filter Real

private lemma eventually_rpow_le_logb_scale {β δ : ℝ} (hβ : β < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ β ≤ δ * ((n : ℝ) / logb 2 n ^ 2) := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (sub_pos.mpr hβ)).bound
    (show 0 < δ * log 2 ^ 2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_gt_atTop (1 : ℕ)]
    with n h hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn1
  have hpow := rpow_pos_of_pos hn0 β
  change ‖log (n : ℝ) ^ (2 : ℝ)‖ ≤ δ * log 2 ^ 2 * ‖(n : ℝ) ^ (1 - β)‖ at h
  rw [rpow_two, norm_of_nonneg (sq_nonneg _), norm_of_nonneg (rpow_nonneg hn0.le _),
    rpow_sub hn0, rpow_one, ← mul_div_assoc, le_div_iff₀ hpow] at h
  rw [logb, div_pow, div_div_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (pow_pos (log_pos hn1) 2)]
  linarith only [h]

/-- For `c < √C`, a threshold of size at most `A 2 ^ (c √(k (t-1)))` gives
the greedy colour bound with coefficient `C + δ`, uniformly in the clique size. -/
theorem exists_t_of_threshold_le_rpow {M : ℕ → ℕ → ℕ} {A c C δ : ℝ}
    (hA : 0 < A) (hc : 0 ≤ c) (hC : 0 < C) (hcC : c < √C) (hδ : 0 < δ)
    (hM : ∀ k t : ℕ, 0 < t →
      (M k t : ℝ) ≤ A * (2 : ℝ) ^ (c * √((k : ℝ) * ((t - 1 : ℕ) : ℝ)))) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      ∃ t : ℕ, 0 < t ∧ ((n / t + M k t : ℕ) : ℝ) ≤ (C + δ) * k * ((n : ℝ) / logb 2 n ^ 2) := by
  let β := c / √C
  have hβ : β < 1 := (div_lt_one (sqrt_pos.mpr hC)).2 hcC
  filter_upwards [eventually_rpow_le_logb_scale hβ (div_pos hδ hA), eventually_gt_atTop (1 : ℕ)]
    with n hsmall hn k hk
  let L := logb 2 n
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := logb_pos (by norm_num) hn1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk1
  let s := L ^ 2 / (C * k)
  have hs : 0 < s := by dsimp [s]; positivity
  let t := ⌈s⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr hs
  refine ⟨t, ht, ?_⟩
  have hgreedy : ((n / t : ℕ) : ℝ) ≤ C * k * ((n : ℝ) / L ^ 2) := calc
    _ ≤ (n : ℝ) / t := Nat.cast_div_le
    _ ≤ (n : ℝ) / s := div_le_div_of_nonneg_left (by positivity) hs (Nat.le_ceil s)
    _ = _ := by dsimp [s]; rw [div_div_eq_mul_div]; ring
  have hpred : ((t - 1 : ℕ) : ℝ) ≤ s := by
    rw [Nat.cast_sub ht, Nat.cast_one]
    change (⌈s⌉₊ : ℝ) - 1 ≤ s
    linarith only [Nat.ceil_lt_add_one hs.le]
  have hsqrt : √((k : ℝ) * ((t - 1 : ℕ) : ℝ)) ≤ L / √C := by
    rw [sqrt_le_left (by positivity), div_pow, sq_sqrt hC.le]
    calc
      _ ≤ (k : ℝ) * s := mul_le_mul_of_nonneg_left hpred hk0.le
      _ = L ^ 2 / C := by dsimp [s]; field_simp
  have hexp : (2 : ℝ) ^ (c * √((k : ℝ) * ((t - 1 : ℕ) : ℝ))) ≤ (n : ℝ) ^ β := calc
    _ ≤ (2 : ℝ) ^ (L * β) := by
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      calc _ ≤ c * (L / √C) := mul_le_mul_of_nonneg_left hsqrt hc
           _ = L * β := by dsimp [β]; ring
    _ = _ := by
      rw [rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact congrArg (· ^ β) (rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans hn1))
  have hramsey : (M k t : ℝ) ≤ δ * k * ((n : ℝ) / L ^ 2) := calc
    _ ≤ A * (n : ℝ) ^ β := (hM k t ht).trans (mul_le_mul_of_nonneg_left hexp hA.le)
    _ ≤ A * (δ / A * ((n : ℝ) / L ^ 2)) := mul_le_mul_of_nonneg_left hsmall hA.le
    _ = δ * ((n : ℝ) / L ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hδ.le hk1) (by positivity)
  rw [Nat.cast_add]
  calc
    _ ≤ C * k * ((n : ℝ) / L ^ 2) + δ * k * ((n : ℝ) / L ^ 2) := add_le_add hgreedy hramsey
    _ = _ := by rw [add_mul, add_mul]

/-- For every `ε > 0`, one threshold in `n` gives the coefficient `4 + ε`
in the Ramsey and greedy colouring bounds for every clique size `k ≥ 1`. -/
theorem exists_t_m_sharp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      ∃ t m : ℕ, 0 < t ∧ Nat.choose (k + t - 1) k ≤ m ∧
        ((n / t + m : ℕ) : ℝ) ≤ (4 + ε) * k * ((n : ℝ) / logb 2 n ^ 2) := by
  have h := exists_t_of_threshold_le_rpow (M := fun k t => (k + t - 1).choose k)
    (A := 1) (c := 2) (C := 4 + ε / 2) one_pos (by norm_num) (by positivity)
    (lt_sqrt_of_sq_lt (by linarith)) (half_pos hε) fun k t ht => by
      simpa only [one_mul] using choose_add_sub_one_le_two_rpow k t ht _ le_rfl
  filter_upwards [h] with n hn k hk
  obtain ⟨t, ht, hbound⟩ := hn k hk
  exact ⟨t, _, ht, le_rfl, by simpa only [add_assoc, add_halves] using hbound⟩

/-- The sharp colouring parameters give an eventual upper coefficient of `4 + ε`. -/
theorem upper : type_of% @_root_.Erdos627.erdos_627.variants.upper := by
  intro ε hε
  filter_upwards [exists_t_m_sharp ε hε] with n hn
  refine maxChromaticCliqueRatio_le_of_parameters (by positivity) ?_
  simpa only [mul_right_comm (4 + ε)] using hn

end ErdosSwarm.Erdos627
