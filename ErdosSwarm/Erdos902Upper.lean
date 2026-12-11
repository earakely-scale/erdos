import ErdosSwarm.Erdos902Lower

/-!
# Erdős Problem 902: Erdős's upper bound `f(n) ≤ (log 2 + ε) n² 2ⁿ`

FC's `Erdos902.f n` is the least number of vertices of a tournament with Schütte's property `S_n`
(every `n` vertices are dominated by one other vertex). Erdős [Er63c] showed by a random
tournament that `f(n) ≤ (log 2 + o(1)) n² 2ⁿ`.

The counting half is already in `ErdosSwarm.Erdos902Lower`: `exists_tour_of_lt` gives a
tournament with property `S_n` on `m` vertices whenever
`C(m,n) (2ⁿ - 1)^(m-n) < 2^(n(m-n))`. This file does the analysis.

* `choose_mul_lt_of_log_lt`: with `C(m,n) ≤ mⁿ` and `2ⁿ - 1 ≤ 2ⁿ e^(-1/2ⁿ)` (from
  `1 - x ≤ e^(-x)`), the counting condition holds as soon as `n log m < (m - n) / 2ⁿ`.
* `f_le_of_log_lt`: then `f n ≤ m`.
* `eventually_log_lt`: for `c = log 2 + ε` and `m = ⌊c n² 2ⁿ⌋`, eventually `n ≤ m` and
  `n log m < (m - n) / 2ⁿ`. Here `log m ≤ log c + 2 log n + n log 2` and
  `(m - n) / 2ⁿ > c n² - 1`, so it suffices that `n log c + 2 n log n + 1 ≤ ε n²`, which holds
  eventually because `log n = o(n)`.
* `erdos_upper`: FC's solved variant `erdos_902.variants.erdos_upper`.
-/

open Filter Real

namespace ErdosSwarm.Erdos902

/-- `2ⁿ - 1 ≤ 2ⁿ e^(-1/2ⁿ)`, from `1 - x ≤ e^(-x)`. -/
lemma two_pow_sub_one_le (n : ℕ) :
    (2 : ℝ) ^ n - 1 ≤ 2 ^ n * exp (-(1 / 2 ^ n)) := by
  have hq : (0 : ℝ) < 2 ^ n := by positivity
  have h := add_one_le_exp (-(1 / (2 : ℝ) ^ n))
  have e : (2 : ℝ) ^ n - 1 = 2 ^ n * (-(1 / 2 ^ n) + 1) := by field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h hq.le

/-- The counting condition of `exists_tour_of_lt` holds once `n log m < (m - n) / 2ⁿ`. -/
lemma choose_mul_lt_of_log_lt {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m)
    (hlog : n * log m < ((m : ℝ) - n) / 2 ^ n) :
    m.choose n * (2 ^ n - 1) ^ (m - n) < 2 ^ (n * (m - n)) := by
  have hq : (0 : ℝ) < 2 ^ n := by positivity
  have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = 2 ^ n - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; simp
  have hk : (((m - n : ℕ) : ℝ)) = (m : ℝ) - n := by rw [Nat.cast_sub hnm]
  -- `mⁿ e^(-(m-n)/2ⁿ) < 1`
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ n = exp (n * log m) := by
    rw [← log_pow, exp_log (by positivity)]
  have hlt1 : (m : ℝ) ^ n * exp (-(((m - n : ℕ) : ℝ) / 2 ^ n)) < 1 := by
    rw [hpow, ← exp_add, hk, exp_lt_one_iff]
    linarith
  -- `(2ⁿ - 1)^(m-n) ≤ 2^(n(m-n)) e^(-(m-n)/2ⁿ)`
  have h0 : (0 : ℝ) ≤ 2 ^ n - 1 := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hsub : ((2 : ℝ) ^ n - 1) ^ (m - n) ≤
      (2 : ℝ) ^ (n * (m - n)) * exp (-(((m - n : ℕ) : ℝ) / 2 ^ n)) := by
    calc ((2 : ℝ) ^ n - 1) ^ (m - n) ≤ (2 ^ n * exp (-(1 / 2 ^ n))) ^ (m - n) :=
          pow_le_pow_left₀ h0 (two_pow_sub_one_le n) _
      _ = (2 : ℝ) ^ (n * (m - n)) * exp (-(((m - n : ℕ) : ℝ) / 2 ^ n)) := by
          rw [mul_pow, ← pow_mul, ← exp_nat_mul]
          congr 2
          ring
  have hch : (m.choose n : ℝ) ≤ (m : ℝ) ^ n := by exact_mod_cast Nat.choose_le_pow m n
  have key : ((m.choose n * (2 ^ n - 1) ^ (m - n) : ℕ) : ℝ) < ((2 ^ (n * (m - n)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hcast]
    push_cast
    have hE : (0 : ℝ) ≤ 2 ^ (n * (m - n)) := by positivity
    calc (m.choose n : ℝ) * ((2 : ℝ) ^ n - 1) ^ (m - n)
        ≤ (m : ℝ) ^ n * ((2 : ℝ) ^ (n * (m - n)) * exp (-(((m - n : ℕ) : ℝ) / 2 ^ n))) :=
          mul_le_mul hch hsub (pow_nonneg h0 _) (by positivity)
      _ = ((m : ℝ) ^ n * exp (-(((m - n : ℕ) : ℝ) / 2 ^ n))) * 2 ^ (n * (m - n)) := by ring
      _ < 1 * 2 ^ (n * (m - n)) := mul_lt_mul_of_pos_right hlt1 (by positivity)
      _ = 2 ^ (n * (m - n)) := one_mul _
  exact_mod_cast key

/-- If `n ≤ m`, `0 < m` and `n log m < (m - n) / 2ⁿ`, then `f n ≤ m`. -/
theorem f_le_of_log_lt {n m : ℕ} (hnm : n ≤ m) (hm : 0 < m)
    (hlog : n * log m < ((m : ℝ) - n) / 2 ^ n) : Erdos902.f n ≤ m := by
  obtain ⟨σ, hσ⟩ := exists_tour_of_lt (choose_mul_lt_of_log_lt hnm hm hlog)
  exact Nat.sInf_le ⟨hnm, tour σ, tour_isTournament σ, hσ⟩

/-- For `c = log 2 + ε` and `m = ⌊c n² 2ⁿ⌋`, eventually `n ≤ m`, `0 < m` and
`n log m < (m - n) / 2ⁿ`. -/
lemma eventually_log_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let m := ⌊(log 2 + ε) * n ^ 2 * 2 ^ n⌋₊
      n ≤ m ∧ 0 < m ∧ n * log m < ((m : ℝ) - n) / 2 ^ n := by
  set c := log 2 + ε with hc
  have hc0 : 0 < c := by have := log_pos (by norm_num : (1 : ℝ) < 2); linarith
  -- `log n ≤ (ε/4) n` eventually
  have hlo : ∀ᶠ n : ℕ in atTop, log (n : ℝ) ≤ ε / 4 * n := by
    have h := (isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < ε / 4))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlog0 : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn1)
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hn0] using hn
  -- `(c + 1) n ≤ (ε/2) n²` eventually
  have hlin : ∀ᶠ n : ℕ in atTop, (c + 1) * n ≤ ε / 2 * n ^ 2 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * (c + 1) / ε)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : 2 * (c + 1) / ε ≤ n := hN.trans (by exact_mod_cast hn)
    have h2 : 2 * (c + 1) ≤ ε * n := by rw [div_le_iff₀ hε] at hn'; linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  filter_upwards [hlo, hlin, eventually_ge_atTop 1] with n hlo hlin hn1
  intro m
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hq : (0 : ℝ) < 2 ^ n := by positivity
  set X := c * n ^ 2 * 2 ^ n with hX
  -- `n + 1 ≤ 2ⁿ`
  have hq1 : (n : ℝ) + 1 ≤ 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    exact_mod_cast this
  have hXlo : X - 1 < m := Nat.sub_one_lt_floor X
  have hXhi : (m : ℝ) ≤ X := Nat.floor_le (by positivity)
  -- `n + 1 ≤ X`, hence `n ≤ m`
  have hlog2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have hnX : (n : ℝ) + 2 ≤ X := by
    -- `X ≥ c n² (n+1)` and `c n² ≥ (c+1) n - n ≥ ...`; use `(c+1) n ≤ (ε/2) n² ≤ c n²`
    have h1 : (c + 1) * n ≤ c * n ^ 2 := by
      have : ε / 2 * (n : ℝ) ^ 2 ≤ c * n ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      linarith
    have h2 : c * (n : ℝ) ^ 2 * 1 ≤ X := by
      rw [hX]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact one_le_pow₀ (by norm_num)
    nlinarith
  have hnm : n ≤ m := by
    have : (n : ℝ) < m := by linarith
    exact_mod_cast this.le
  have hm0 : 0 < m := lt_of_lt_of_le hn1 hnm
  refine ⟨hnm, hm0, ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnpos : (0 : ℝ) < n := by linarith
  -- `log m ≤ log c + 2 log n + n log 2`
  have hlogm : log (m : ℝ) ≤ log c + 2 * log n + n * log 2 := by
    calc log (m : ℝ) ≤ log X := log_le_log hmpos hXhi
      _ = log c + 2 * log n + n * log 2 := by
          rw [hX, log_mul (by positivity) (by positivity), log_mul (by positivity)
            (by positivity), log_pow, log_pow]
          push_cast; ring
  -- `log c ≤ c`
  have hlc : log c ≤ c := (log_le_sub_one_of_pos hc0).trans (by linarith)
  -- `(m - n) / 2ⁿ > c n² - 1`
  have hrhs : c * n ^ 2 - 1 < ((m : ℝ) - n) / 2 ^ n := by
    rw [lt_div_iff₀ hq]
    have : X = c * n ^ 2 * 2 ^ n := hX
    nlinarith
  calc (n : ℝ) * log m ≤ n * (log c + 2 * log n + n * log 2) :=
        mul_le_mul_of_nonneg_left hlogm hnpos.le
    _ ≤ c * n ^ 2 - 1 := by
        have e1 : (n : ℝ) * log c ≤ n * c := mul_le_mul_of_nonneg_left hlc hnpos.le
        have e2 : (n : ℝ) * log n ≤ n * (ε / 4 * n) := mul_le_mul_of_nonneg_left hlo hnpos.le
        rw [hc] at hlin e1 ⊢
        nlinarith
    _ < ((m : ℝ) - n) / 2 ^ n := hrhs

/-- FC's solved variant `erdos_902.variants.erdos_upper` (Erdős 1963): for every `ε > 0`,
eventually `f(n) ≤ (log 2 + ε) n² 2ⁿ`. -/
theorem erdos_upper : type_of% @_root_.Erdos902.erdos_902.variants.erdos_upper := by
  intro ε hε
  filter_upwards [eventually_log_lt hε] with n hn
  obtain ⟨hnm, hm0, hlog⟩ := hn
  calc (Erdos902.f n : ℝ) ≤ (⌊(log 2 + ε) * n ^ 2 * 2 ^ n⌋₊ : ℕ) := by
        exact_mod_cast f_le_of_log_lt hnm hm0 hlog
    _ ≤ (log 2 + ε) * n ^ 2 * 2 ^ n := Nat.floor_le (by
        have := log_pos (by norm_num : (1 : ℝ) < 2)
        positivity)

end ErdosSwarm.Erdos902
