import Mathlib
import FormalConjectures.ErdosProblems.«394»

/-!
# Erdős #394: `∑_{n ≤ x} t₂(n) ≫ x² / log x`

FC `Erdos394.erdos_394.variants.lower_bound`. Here `t₂(n)` is the least `m > 0` with
`n ∣ m(m+1)`.

**Argument.** For a prime `p`, `p ∣ m(m+1)` forces `p ∣ m` or `p ∣ m + 1`, so
`t₂(p) ≥ p - 1` (`pred_le_t_two`). Let `y = ⌊n/4⌋`. Every prime `p ∈ (y, n]` has
`t₂(p) ≥ y ≥ y · log p / log n`, so `∑_{k ≤ n} t₂(k) ≥ (y / log n)(θ(n) - θ(y))`
(`mul_theta_sub_le_sum`). Mathlib's Chebyshev bounds give `θ(n) ≥ n log 2 - log(n+1) - 2√n log n`
(`Chebyshev.theta_ge`) and `θ(y) ≤ y log 4 ≤ (n/2) log 2` (`Chebyshev.theta_le_log4_mul_x`).
Since `√n log n = o(n)`, eventually `θ(n) - θ(y) ≥ (n/4) log 2` and `y ≥ n/8`, so
`∑_{k ≤ n} t₂(k) ≥ (log 2 / 32) n² / log n` (`lower_bound`).
-/

namespace ErdosSwarm.Erdos394

open Filter Real Asymptotics Finset Chebyshev _root_.Erdos394

/-- For a prime `p`, `t₂(p) ≥ p - 1`. -/
theorem pred_le_t_two {p : ℕ} (hp : p.Prime) : p - 1 ≤ t 2 p := by
  have h2 := hp.two_le
  have hne : {m : ℕ | 0 < m ∧ p ∣ ∏ i ∈ range 2, (m + i)}.Nonempty := by
    refine ⟨p - 1, by omega, ?_⟩
    simp only [prod_range_succ, prod_range_zero, one_mul, add_zero]
    rw [show p - 1 + 1 = p by omega]
    exact dvd_mul_left p (p - 1)
  have hmem : 0 < t 2 p ∧ p ∣ ∏ i ∈ range 2, (t 2 p + i) := Nat.sInf_mem hne
  obtain ⟨hpos, hd⟩ := hmem
  simp only [prod_range_succ, prod_range_zero, one_mul, add_zero] at hd
  rcases hp.dvd_mul.1 hd with h | h
  · have := Nat.le_of_dvd hpos h
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos _) h
    omega

/-- The primes in `(y, n]` give `(y / log n)(θ(n) - θ(y)) ≤ ∑_{k ≤ n} t₂(k)`. -/
theorem mul_theta_sub_le_sum (n y : ℕ) (hyn : y ≤ n) (hn : 2 ≤ n) :
    (y : ℝ) / log n * (θ n - θ y) ≤ ∑ k ∈ Icc 1 n, (t 2 k : ℝ) := by
  set Q := (Nat.primesLE n).filter (fun p => y < p) with hQ
  have hlogn : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  -- `θ n - θ y` is the sum of `log p` over `Q`.
  have hθ : θ n - θ y = ∑ p ∈ Q, log (p : ℝ) := by
    rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log,
      ← sum_filter_add_sum_filter_not (Nat.primesLE n) (fun p => y < p)]
    have : (Nat.primesLE n).filter (fun p => ¬ y < p) = Nat.primesLE y := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE, not_lt]
      constructor
      · rintro ⟨⟨_, hp⟩, hpy⟩
        exact ⟨hpy, hp⟩
      · rintro ⟨hpy, hp⟩
        exact ⟨⟨hpy.trans hyn, hp⟩, hpy⟩
    rw [this]
    ring
  rw [hθ, mul_sum]
  have hsub : Q ⊆ Icc 1 n := by
    intro p hp
    rw [hQ, mem_filter, Nat.mem_primesLE] at hp
    exact mem_Icc.2 ⟨hp.1.2.one_lt.le, hp.1.1⟩
  calc ∑ p ∈ Q, (y : ℝ) / log n * log p ≤ ∑ p ∈ Q, (t 2 p : ℝ) := by
        apply sum_le_sum
        intro p hp
        rw [hQ, mem_filter, Nat.mem_primesLE] at hp
        obtain ⟨⟨hpn, hpp⟩, hyp⟩ := hp
        have hlogp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpp.one_lt.le)
        have hlogle : log (p : ℝ) ≤ log n :=
          log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpn)
        have hyt : (y : ℝ) ≤ t 2 p := by
          have := pred_le_t_two hpp
          exact_mod_cast (show y ≤ t 2 p by omega)
        calc (y : ℝ) / log n * log p = y * (log p / log n) := by ring
          _ ≤ y * 1 := by
            gcongr
            exact (div_le_one hlogn).2 hlogle
          _ ≤ t 2 p := by simpa using hyt
    _ ≤ ∑ k ∈ Icc 1 n, (t 2 k : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)

/-- `√x · log x = o(x)` along the naturals. -/
theorem sqrt_mul_log_isLittleO :
    (fun n : ℕ => √(n : ℝ) * log n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have h1 : (fun x : ℝ => √x * log x) =o[atTop] (fun x : ℝ => √x * x ^ (1 / 2 : ℝ)) :=
    (isBigO_refl _ _).mul_isLittleO (isLittleO_log_rpow_atTop (by norm_num))
  have h2 : (fun x : ℝ => √x * x ^ (1 / 2 : ℝ)) =ᶠ[atTop] (fun x : ℝ => x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← sqrt_eq_rpow, mul_self_sqrt hx]
  exact (h1.congr' EventuallyEq.rfl h2).comp_tendsto tendsto_natCast_atTop_atTop

/-- **Erdős #394, lower bound** (FC `erdos_394.variants.lower_bound`):
`x² / log x = O(∑_{n ≤ x} t₂(n))`, with constant `32 / log 2`. -/
theorem lower_bound : type_of% @_root_.Erdos394.erdos_394.variants.lower_bound := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  refine IsBigO.of_bound (32 / log 2) ?_
  filter_upwards [sqrt_mul_log_isLittleO.bound (show 0 < log 2 / 12 by positivity),
    eventually_ge_atTop 16] with n hb hn
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogn : 0 < log (n : ℝ) := log_pos (by linarith)
  have hsq : 0 ≤ √(n : ℝ) := sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hsq hlogn.le), Real.norm_of_nonneg hnpos.le] at hb
  -- `log (n + 1) ≤ √n log n`.
  have h4sq : (4 : ℝ) ≤ √(n : ℝ) := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hn'
  have hlog1 : log ((n : ℝ) + 1) ≤ √(n : ℝ) * log n := by
    have : log ((n : ℝ) + 1) ≤ log ((n : ℝ) ^ 2) :=
      log_le_log (by linarith) (by nlinarith)
    rw [log_pow] at this
    push_cast at this
    nlinarith
  set y := n / 4 with hy
  have hyn : y ≤ n := Nat.div_le_self n 4
  have hy4 : (n : ℝ) ≤ 4 * y + 3 := by
    have : n ≤ 4 * y + 3 := by omega
    exact_mod_cast this
  have hy4' : 4 * (y : ℝ) ≤ n := by
    have : 4 * y ≤ n := by omega
    exact_mod_cast this
  have hθn := theta_ge n
  have hθy := theta_le_log4_mul_x (x := (y : ℝ)) (Nat.cast_nonneg y)
  have hgap : log 2 / 4 * n ≤ θ n - θ y := by nlinarith
  have hmain := mul_theta_sub_le_sum n y hyn (by omega)
  have hS : 0 ≤ ∑ k ∈ Icc 1 ⌊n⌋₊, (t 2 k : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hfl : ⌊n⌋₊ = n := Nat.floor_natCast (R := ℕ) n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hS, hfl]
  rw [hfl] at hS
  have hy8 : (n : ℝ) / 8 ≤ y := by linarith
  have key : log 2 / 32 * ((n : ℝ) ^ 2 / log n) ≤ ∑ k ∈ Icc 1 n, (t 2 k : ℝ) := by
    refine le_trans ?_ hmain
    have : log 2 / 32 * (n : ℝ) ^ 2 ≤ (y : ℝ) * (θ n - θ y) := by
      calc log 2 / 32 * (n : ℝ) ^ 2 = (n / 8) * (log 2 / 4 * n) := by ring
        _ ≤ y * (θ n - θ y) := by
          apply mul_le_mul hy8 hgap (by positivity) (Nat.cast_nonneg _)
    calc log 2 / 32 * ((n : ℝ) ^ 2 / log n) = log 2 / 32 * (n : ℝ) ^ 2 / log n := by ring
      _ ≤ (y : ℝ) * (θ n - θ y) / log n := by gcongr
      _ = (y : ℝ) / log n * (θ n - θ y) := by ring
  calc (n : ℝ) ^ 2 / log n = 32 / log 2 * (log 2 / 32 * ((n : ℝ) ^ 2 / log n)) := by
        field_simp
    _ ≤ 32 / log 2 * ∑ k ∈ Icc 1 n, (t 2 k : ℝ) := by gcongr

end ErdosSwarm.Erdos394
