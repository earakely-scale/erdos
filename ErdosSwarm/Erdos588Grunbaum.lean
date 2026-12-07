import FormalConjectures.ErdosProblems.«588»

/-!
# Erdős #588: Grünbaum's bound and its failure as the true order, from Solymosi–Stojaković

`Erdos588.numLinesWithPointsMax k n` is `f_k(n)`. The FC variant
`erdos_588.variants.solymosi_stojakovic` says that for `k ≥ 4` there are `c, C > 0` with
`c * n ^ (2 - C / √(log n)) ≤ f_k(n)` for all large `n`.

This file proves, with no further input, that this statement implies the two FC variants
* `erdos_588.variants.grunbaum`: `c * n ^ (1 + 1 / (k - 2)) ≤ f_k(n)` eventually, and
* `erdos_588.variants.grunbaum_order`: `f_k(n)` is not `O(n ^ (1 + 1 / (k - 2)))`.

Proof. The exponent `2 - C / √(log n)` tends to `2`. So for any `b < 2` it is eventually at
least `b`, and then `n ^ b ≤ n ^ (2 - C / √(log n))` for `n ≥ 1`
(`eventually_le_rpow_of_solymosi_stojakovic`). For `k ≥ 4` the Grünbaum exponent
`a = 1 + 1 / (k - 2)` is at most `3 / 2 < 2`; taking `b = a` gives `grunbaum`. For
`grunbaum_order`, take `b = (2 + a) / 2 > a`: a bound `f_k(n) ≤ M * n ^ a` would give
`c * n ^ b ≤ M * n ^ a`, i.e. `n ^ (b - a) ≤ M / c`, for all large `n`, but `n ^ (b - a) → ∞`.

The two implications are `grunbaum_of_solymosi_stojakovic` and
`grunbaum_order_of_solymosi_stojakovic`. Their hypothesis and conclusions are the FC statements,
taken with `type_of%`.
-/

open Filter Asymptotics

namespace ErdosSwarm.Erdos588

/-- If `c * n ^ (2 - C / √(log n)) ≤ f n` eventually, then for every exponent `b < 2`,
`c * n ^ b ≤ f n` eventually (when `c ≥ 0`). -/
theorem eventually_le_rpow_of_solymosi_stojakovic {f : ℕ → ℝ} {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤ f n)
    {b : ℝ} (hb : b < 2) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ b ≤ f n := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ ↦ C / Real.sqrt (Real.log (n : ℝ))) atTop (nhds 0) :=
    hsqrt.const_div_atTop C
  have hsmall : ∀ᶠ n : ℕ in atTop, C / Real.sqrt (Real.log (n : ℝ)) < 2 - b :=
    (tendsto_order.1 hzero).2 _ (by linarith)
  filter_upwards [h, hsmall, eventually_ge_atTop 1] with n hn hs h1
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  calc c * (n : ℝ) ^ b ≤ c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) := by
        gcongr
        linarith
    _ ≤ f n := hn

/-- For `k ≥ 4` the Grünbaum exponent `1 + 1 / (k - 2)` is less than `2`. -/
theorem grunbaum_exponent_lt_two {k : ℕ} (hk : 4 ≤ k) : 1 + 1 / ((k : ℝ) - 2) < 2 := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have : 1 / ((k : ℝ) - 2) < 1 := by
    rw [div_lt_one hpos]
    linarith
  linarith

/-- A Solymosi–Stojaković-type lower bound beats every power `n ^ a` with `a < 2`:
`f` is not `O(n ^ a)`. -/
theorem not_isBigO_rpow_of_solymosi_stojakovic {f : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤ f n)
    {a : ℝ} (ha : a < 2) :
    ¬ f =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ a) := by
  intro hO
  obtain ⟨M, hM⟩ := hO.bound
  set b := (2 + a) / 2 with hb_def
  have hab : 0 < b - a := by rw [hb_def]; linarith
  have hlow := eventually_le_rpow_of_solymosi_stojakovic hc.le h (b := b) (by rw [hb_def]; linarith)
  have hbig : ∀ᶠ n : ℕ in atTop, M / c < (n : ℝ) ^ (b - a) :=
    ((tendsto_rpow_atTop hab).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨n, ⟨hn1, hlow⟩, hM, hbig⟩ :=
    (((eventually_ge_atTop 1).and hlow).and (hM.and hbig)).exists
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hna : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hnpos a
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hna] at hM
  have hsplit : (n : ℝ) ^ b = (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := by
    rw [← Real.rpow_add hnpos]
    ring_nf
  have key : c * (n : ℝ) ^ (b - a) * (n : ℝ) ^ a ≤ M * (n : ℝ) ^ a := by
    calc c * (n : ℝ) ^ (b - a) * (n : ℝ) ^ a = c * (n : ℝ) ^ b := by rw [hsplit]; ring
      _ ≤ f n := hlow
      _ ≤ |f n| := le_abs_self _
      _ ≤ M * (n : ℝ) ^ a := hM
  have key' : c * (n : ℝ) ^ (b - a) ≤ M := le_of_mul_le_mul_right key hna
  have : M / c < M / c := by
    calc M / c < (n : ℝ) ^ (b - a) := hbig
      _ ≤ M / c := by rw [le_div_iff₀ hc]; linarith
  exact lt_irrefl _ this

/-- **Solymosi–Stojaković ⇒ Grünbaum.** The FC statement `erdos_588.variants.solymosi_stojakovic`
implies the FC statement `erdos_588.variants.grunbaum`. -/
theorem grunbaum_of_solymosi_stojakovic
    (h : type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic) :
    type_of% @_root_.Erdos588.erdos_588.variants.grunbaum := by
  intro k hk
  obtain ⟨c, hc, C, -, hSS⟩ := h k hk
  exact ⟨c, hc, eventually_le_rpow_of_solymosi_stojakovic hc.le hSS (grunbaum_exponent_lt_two hk)⟩

/-- **Solymosi–Stojaković ⇒ Grünbaum's bound is not the true order.** The FC statement
`erdos_588.variants.solymosi_stojakovic` implies the FC statement
`erdos_588.variants.grunbaum_order`. -/
theorem grunbaum_order_of_solymosi_stojakovic
    (h : type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic) :
    type_of% @_root_.Erdos588.erdos_588.variants.grunbaum_order := by
  intro k hk
  obtain ⟨c, hc, C, -, hSS⟩ := h k hk
  exact not_isBigO_rpow_of_solymosi_stojakovic hc hSS (grunbaum_exponent_lt_two hk)

end ErdosSwarm.Erdos588
