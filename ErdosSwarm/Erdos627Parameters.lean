import ErdosSwarm.Erdos627Binomial

/-!
# Uniform Ramsey and colouring parameters for Erdős problem 627

Write `L = log₂ n` and `C = 4 + ε / 2`. Rounding `L² / (C k)` up to `t`
gives `n / t ≤ C k n / L²` and `k (t - 1) ≤ L² / C`. The sharp binomial
estimate then bounds the Ramsey threshold by `n ^ (2 / √C)` for every `k ≥ 1`.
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

/-- For every `ε > 0`, one threshold in `n` gives the coefficient `4 + ε`
in the Ramsey and greedy colouring bounds for every clique size `k ≥ 1`. -/
theorem exists_t_m_sharp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      ∃ t m : ℕ, 0 < t ∧ Nat.choose (k + t - 1) k ≤ m ∧
        ((n / t + m : ℕ) : ℝ) ≤ (4 + ε) * k * ((n : ℝ) / logb 2 n ^ 2) := by
  let C := 4 + ε / 2
  let β := 2 / √C
  have hC : 0 < C := by dsimp [C]; positivity
  have hβ : β < 1 := by
    change 2 / √C < 1
    rw [div_lt_one (sqrt_pos.mpr hC), lt_sqrt (by norm_num)]
    dsimp [C]
    linarith
  filter_upwards [eventually_rpow_le_logb_scale hβ (half_pos hε), eventually_gt_atTop (1 : ℕ)]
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
  refine ⟨t, (k + t - 1).choose k, ht, le_rfl, ?_⟩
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
  have hramsey : (((k + t - 1).choose k : ℕ) : ℝ) ≤ ε / 2 * k * ((n : ℝ) / L ^ 2) := calc
    _ ≤ (2 : ℝ) ^ (L * β) := by
      apply choose_add_sub_one_le_two_rpow k t ht
      calc
        _ ≤ 2 * (L / √C) := by gcongr
        _ = L * β := by dsimp [β]; ring
    _ = (n : ℝ) ^ β := by
      rw [rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact congrArg (· ^ β) (rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans hn1))
    _ ≤ ε / 2 * ((n : ℝ) / L ^ 2) := hsmall
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (half_pos hε).le hk1) (by positivity)
  rw [Nat.cast_add]
  calc
    _ ≤ C * k * ((n : ℝ) / L ^ 2) + ε / 2 * k * ((n : ℝ) / L ^ 2) := add_le_add hgreedy hramsey
    _ = _ := by dsimp [C, L]; ring

end ErdosSwarm.Erdos627
