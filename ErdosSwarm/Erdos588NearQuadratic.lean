import Mathlib
import ErdosSwarm.Erdos588Monotone

/-!
# From the finite grid-direction bound to a near-quadratic lower bound (Erdős problem 588)

Step 3 of the Solymosi–Stojaković route in #588 thread entry 19535. The finite bound of step 2
reads, for a fixed `k`,
`m^(2d) ≤ (1 + d (m-1)^2) · f(k (k m)^d)` for all `m, d ≥ 1`.
This file shows, for any monotone `f : ℕ → ℕ` with that property, that
`c · n^(2 - C / √(log n)) ≤ f n` for some `c, C > 0` and all large `n`.

Paper proof. Take `m = 2^d` and `N_d = k (k 2^d)^d = k^(d+1) 2^(d²)`. Since
`1 + d (2^d - 1)^2 ≤ (d+1) 4^d ≤ 8^d`, the finite bound gives `4^(d²) ≤ 8^d f(N_d)`.
For `N_d ≤ n < N_(d+1)`, monotonicity and `n² < N_(d+1)² = 4 k⁴ (16 k²)^d 4^(d²)` give
`n² ≤ A B^d f(n)` with `A = 4 k⁴` and `B = 128 k²`. Also `2^(d²) ≤ N_d ≤ n`, so
`d √(log 2) ≤ √(log n)`. With `C = log B / √(log 2)` this gives `B^d ≤ exp (C √(log n))`, and
`n^(2 - C/√(log n)) = n² exp(-C √(log n))`, so `n^(2 - C/√(log n)) / A ≤ f n`.
-/

open Filter Real

namespace ErdosSwarm.Erdos588

/-- The configuration sizes `N_d = k (k 2^d)^d` used with `m = 2^d`. -/
def nearQuadSize (k d : ℕ) : ℕ := k * (k * 2 ^ d) ^ d

theorem nearQuadSize_eq (k d : ℕ) : nearQuadSize k d = k ^ (d + 1) * 2 ^ (d * d) := by
  unfold nearQuadSize
  rw [mul_pow, ← pow_mul]
  ring

theorem two_pow_le_nearQuadSize {k : ℕ} (hk : 1 ≤ k) (d : ℕ) : 2 ^ (d * d) ≤ nearQuadSize k d := by
  rw [nearQuadSize_eq]
  exact Nat.le_mul_of_pos_left _ (pow_pos hk _)

/-- `1 + d (2^d - 1)^2 ≤ 8^d`, written with base `2`. -/
theorem one_add_mul_sq_le (d : ℕ) : 1 + d * (2 ^ d - 1) ^ 2 ≤ 2 ^ (3 * d) := by
  have h1 : (2 ^ d - 1) ^ 2 ≤ 2 ^ (2 * d) := by
    calc (2 ^ d - 1) ^ 2 ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
      _ = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  have h2 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h3 : 1 ≤ 2 ^ (2 * d) := Nat.one_le_two_pow
  calc 1 + d * (2 ^ d - 1) ^ 2 ≤ 2 ^ (2 * d) + d * 2 ^ (2 * d) := by gcongr
    _ = (d + 1) * 2 ^ (2 * d) := by ring
    _ ≤ 2 ^ d * 2 ^ (2 * d) := by gcongr
    _ = 2 ^ (3 * d) := by rw [← pow_add]; ring_nf

/-- On the block `N_d ≤ n < N_(d+1)`, the finite bound gives `n² ≤ 4 k⁴ (128 k²)^d f(n)`. -/
theorem sq_le_of_block {k : ℕ} {f : ℕ → ℕ} (hf : Monotone f)
    (hb : ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) * f (k * (k * m) ^ d))
    {d n : ℕ} (hd : 1 ≤ d) (h1 : nearQuadSize k d ≤ n) (h2 : n < nearQuadSize k (d + 1)) :
    n ^ 2 ≤ 2 ^ 2 * k ^ 4 * (2 ^ 7 * k ^ 2) ^ d * f n := by
  have hbd := hb (2 ^ d) d Nat.one_le_two_pow hd
  have key : 2 ^ (2 * (d * d)) ≤ 2 ^ (3 * d) * f n :=
    calc 2 ^ (2 * (d * d)) = (2 ^ d) ^ (2 * d) := by rw [← pow_mul]; ring_nf
      _ ≤ (1 + d * (2 ^ d - 1) ^ 2) * f (nearQuadSize k d) := hbd
      _ ≤ 2 ^ (3 * d) * f n := Nat.mul_le_mul (one_add_mul_sq_le d) (hf h1)
  have hsq : n ^ 2 < (nearQuadSize k (d + 1)) ^ 2 := Nat.pow_lt_pow_left h2 two_ne_zero
  have hN : (nearQuadSize k (d + 1)) ^ 2 =
      2 ^ 2 * k ^ 4 * (2 ^ (4 * d) * k ^ (2 * d)) * 2 ^ (2 * (d * d)) := by
    rw [nearQuadSize_eq]
    ring
  calc n ^ 2 ≤ (nearQuadSize k (d + 1)) ^ 2 := hsq.le
    _ = 2 ^ 2 * k ^ 4 * (2 ^ (4 * d) * k ^ (2 * d)) * 2 ^ (2 * (d * d)) := hN
    _ ≤ 2 ^ 2 * k ^ 4 * (2 ^ (4 * d) * k ^ (2 * d)) * (2 ^ (3 * d) * f n) := by gcongr
    _ = 2 ^ 2 * k ^ 4 * (2 ^ 7 * k ^ 2) ^ d * f n := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring

/-- Every `n ≥ N_1` lies in a block `N_d ≤ n < N_(d+1)` with `d ≥ 1`. -/
theorem exists_block {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : nearQuadSize k 1 ≤ n) :
    ∃ d, 1 ≤ d ∧ nearQuadSize k d ≤ n ∧ n < nearQuadSize k (d + 1) := by
  have hex : ∃ d, n < nearQuadSize k (d + 1) := by
    refine ⟨n, lt_of_lt_of_le ?_ (two_pow_le_nearQuadSize hk (n + 1))⟩
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ ((n + 1) * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h0
    have h0' : Nat.find hex = 0 := by omega
    have := Nat.find_spec hex
    rw [h0', zero_add] at this
    omega
  · have hpos : 1 ≤ Nat.find hex := by
      by_contra h0
      have h0' : Nat.find hex = 0 := by omega
      have := Nat.find_spec hex
      rw [h0', zero_add] at this
      omega
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel hpos] at hmin
    omega

/-- The real-variable step: `n² ≤ A B^d F` and `d² log 2 ≤ log n` give
`n^(2 - C / √(log n)) / A ≤ F` with `C = log B / √(log 2)`. -/
theorem rpow_le_of_sq_le {A B F : ℝ} (hA : 0 < A) (hB : 1 < B) {n d : ℕ} (hn : 2 ≤ n)
    (hF : (n : ℝ) ^ 2 ≤ A * B ^ d * F) (hd : (d : ℝ) ^ 2 * Real.log 2 ≤ Real.log n) :
    1 / A * (n : ℝ) ^ (2 - Real.log B / Real.sqrt (Real.log 2) / Real.sqrt (Real.log n)) ≤ F := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hB0 : 0 < B := by linarith
  set L := Real.log (n : ℝ) with hLdef
  set C := Real.log B / Real.sqrt (Real.log 2) with hCdef
  have hs2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  have hsqrt : (d : ℝ) * Real.sqrt (Real.log 2) ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg d), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hd
  have hCL : (d : ℝ) * Real.log B ≤ C * Real.sqrt L := by
    calc (d : ℝ) * Real.log B = C * ((d : ℝ) * Real.sqrt (Real.log 2)) := by
          rw [hCdef]; field_simp
      _ ≤ C * Real.sqrt L :=
          mul_le_mul_of_nonneg_left hsqrt (div_nonneg (Real.log_nonneg hB.le) hs2.le)
  have hpow : (n : ℝ) ^ (2 - C / Real.sqrt L) = Real.exp (2 * L - C * Real.sqrt L) := by
    rw [Real.rpow_def_of_pos hn0, ← hLdef]
    congr 1
    rw [show L * (2 - C / Real.sqrt L) = 2 * L - C * (L / Real.sqrt L) by ring, Real.div_sqrt]
  have hn2 : (n : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [two_mul, Real.exp_add, hLdef, Real.exp_log hn0, sq]
  have hBd : B ^ d = Real.exp (d * Real.log B) := by
    rw [Real.exp_nat_mul, Real.exp_log hB0]
  calc 1 / A * (n : ℝ) ^ (2 - C / Real.sqrt L) = 1 / A * Real.exp (2 * L - C * Real.sqrt L) := by
        rw [hpow]
    _ ≤ 1 / A * Real.exp (2 * L - d * Real.log B) := by gcongr
    _ = (n : ℝ) ^ 2 / (A * B ^ d) := by
        rw [Real.exp_sub, hn2, hBd]; field_simp
    _ ≤ F := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hF]

/-- **Near-quadratic lower bound from the finite grid-direction bound.** If `f : ℕ → ℕ` is
monotone and `m^(2d) ≤ (1 + d (m-1)^2) f(k (k m)^d)` for all `m, d ≥ 1`, then
`c · n^(2 - C/√(log n)) ≤ f n` for some `c, C > 0` and all large `n`. -/
theorem near_quadratic_of_grid_bound {k : ℕ} (hk : 1 ≤ k) {f : ℕ → ℕ} (hf : Monotone f)
    (hb : ∀ m d : ℕ, 1 ≤ m → 1 ≤ d → m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) * f (k * (k * m) ^ d)) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - C / Real.sqrt (Real.log (n : ℝ))) ≤ (f n : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hB : (1 : ℝ) < 2 ^ 7 * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
    nlinarith
  refine ⟨1 / (2 ^ 2 * (k : ℝ) ^ 4), by positivity,
    Real.log (2 ^ 7 * (k : ℝ) ^ 2) / Real.sqrt (Real.log 2),
    div_pos (Real.log_pos hB) (Real.sqrt_pos.2 (Real.log_pos one_lt_two)), ?_⟩
  filter_upwards [eventually_ge_atTop (nearQuadSize k 1)] with n hn
  obtain ⟨d, hd, h1, h2⟩ := exists_block hk hn
  have hnat := sq_le_of_block hf hb hd h1 h2
  have h2n : 2 ≤ n := by
    have : 2 ≤ nearQuadSize k 1 := by
      unfold nearQuadSize; nlinarith
    omega
  have hreal : (n : ℝ) ^ 2 ≤ (2 ^ 2 * (k : ℝ) ^ 4) * (2 ^ 7 * (k : ℝ) ^ 2) ^ d * (f n : ℝ) := by
    exact_mod_cast hnat
  have hdn : (d : ℝ) ^ 2 * Real.log 2 ≤ Real.log n := by
    have hle : (2 : ℝ) ^ (d * d) ≤ n := by
      exact_mod_cast (two_pow_le_nearQuadSize hk d).trans h1
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  exact rpow_le_of_sq_le (by positivity) hB h2n hreal hdn

/-- **Conditional Solymosi–Stojaković.** The FC statement follows from the finite
grid-direction bound for every `k ≥ 4` (step 2 of #588 thread entry 19535), using the accepted
monotonicity of `f_k`. -/
theorem solymosi_stojakovic_of_grid_bound
    (hb : ∀ k : ℕ, 4 ≤ k → ∀ m d : ℕ, 1 ≤ m → 1 ≤ d →
      m ^ (2 * d) ≤
        (1 + d * (m - 1) ^ 2) * _root_.Erdos588.numLinesWithPointsMax k (k * (k * m) ^ d)) :
    type_of% @_root_.Erdos588.erdos_588.variants.solymosi_stojakovic := by
  intro k hk
  exact near_quadratic_of_grid_bound (by omega) (monotone_numLinesWithPointsMax k) (hb k hk)

end ErdosSwarm.Erdos588
