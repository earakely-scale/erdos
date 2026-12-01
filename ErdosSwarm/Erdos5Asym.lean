import ErdosSwarm.Erdos5Run

/-!
# Erdős Problem 5: the asymptotic count for the sieve

Step 4 of the plan: `exists_composite_run` (a simplified Erdős–Rankin construction).
-/

open Real Filter

namespace ErdosSwarm.Erdos5

/-- Polylogarithms are eventually below any multiple of `x / log x`. -/
theorem eventually_pow_log_mul_log_le (K : ℝ) (hK : 0 < K) (z : ℕ) :
    ∀ᶠ x : ℕ in atTop, (K * Real.log x) ^ z * Real.log x ≤ (1 / 4) * x := by
  have h := (isLittleO_pow_log_id_atTop (n := z + 1)).bound
    (show (0 : ℝ) < 1 / (4 * K ^ z) by positivity)
  have h' : ∀ᶠ x : ℕ in atTop, ‖Real.log (x : ℝ) ^ (z + 1)‖ ≤ 1 / (4 * K ^ z) * ‖(x : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h', eventually_ge_atTop 1] with x hx hx1
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hl : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx1)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx0] at hx
  have hKz : 0 < K ^ z := by positivity
  calc (K * Real.log x) ^ z * Real.log x = K ^ z * Real.log (x : ℝ) ^ (z + 1) := by ring
    _ ≤ K ^ z * (1 / (4 * K ^ z) * x) := by gcongr
    _ = (1 / 4) * x := by field_simp

theorem eventually_sqrt_mul_log_le (u : ℕ) (hu : 1 ≤ u) :
    ∀ᶠ x : ℕ in atTop, Real.sqrt ((u : ℝ) * x) * Real.log x ≤ (1 / 4) * x := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
    (show (0 : ℝ) < 1 / (4 * u) by positivity)
  have h' : ∀ᶠ x : ℕ in atTop, ‖Real.log (x : ℝ)‖ ≤ 1 / (4 * u) * ‖(x : ℝ) ^ (1 / 2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h', eventually_ge_atTop 1] with x hx hx1
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hl : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx1)
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hx
  have hs : Real.sqrt ((u : ℝ) * x) ≤ u * Real.sqrt x := by
    rw [Real.sqrt_mul (by positivity)]
    have : Real.sqrt (u : ℝ) ≤ u := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hsx : Real.sqrt (x : ℝ) * Real.sqrt x = x := Real.mul_self_sqrt hx0
  calc Real.sqrt ((u : ℝ) * x) * Real.log x ≤ (u * Real.sqrt x) * (1 / (4 * u) * Real.sqrt x) := by
        gcongr
    _ = (1 / 4) * (Real.sqrt x * Real.sqrt x) := by field_simp
    _ = (1 / 4) * x := by rw [hsx]


set_option maxHeartbeats 800000 in
open Classical in
theorem exists_composite_run_pos (u : ℕ) (hu : 1 ≤ u) : ∀ᶠ x : ℕ in atTop,
    ∃ m : ℕ, x < m ∧ Real.log m ≤ 2 * x ∧ ∀ i ∈ Finset.Icc 1 (u * x), ¬ (m + i).Prime := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  set δ : ℝ := 1 / (100 * ((u : ℝ) + 1) ^ 2) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨z, hz⟩ := exists_primorial_totient_le hδ
  have hδ1 : δ * (u + 1) ^ 2 = 1 / 100 := by rw [hδdef]; field_simp
  have hδu : δ * u ≤ 1 / 100 := by nlinarith
  have hδuu : δ * u * u ≤ 1 / 100 := by nlinarith
  have hδ0 : δ ≤ 1 / 100 := by nlinarith
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu'
  set K : ℝ := 2 * Real.log u + 3 with hKdef
  have hK : 0 < K := by positivity
  have hlog : ∀ᶠ y : ℝ in atTop, Real.log y ≤ (1 / 10) * y := by
    have := isLittleO_log_id_atTop.bound (c := 1 / 10) (by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with y hy hy1
    simpa [abs_of_nonneg (Real.log_nonneg hy1), abs_of_nonneg (by linarith : (0:ℝ) ≤ y)] using hy
  have hlogN : ∀ᶠ x : ℕ in atTop, Real.log ((x : ℝ) + 2) ≤ (1 / 10) * ((x : ℝ) + 2) := by
    have ht : Tendsto (fun x : ℕ => (x : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact ht.eventually hlog
  filter_upwards [eventually_pow_log_mul_log_le K hK z, eventually_sqrt_mul_log_le u hu,
    eventually_card_primes_Ioc, hlogN, eventually_ge_atTop (4 * z + 4)] with x h1 h2 h3 h4 h5
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hl1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  set ℓ := Real.log x with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  -- the candidate count
  set C := (Finset.Icc 1 (u * x)).filter
          (fun n => ∀ p, p.Prime → p ∣ n → p ≤ z ∨ x / 4 < p) with hC
  set S := (Finset.Ioc (x / 4) x).filter Nat.Prime with hS
  have hCc := card_candidates_le z 4 u x (by norm_num)
  have hux : (1 : ℝ) < (u : ℝ) * x := by nlinarith
  -- bound on `Nat.log`
  have hA : ((Nat.log 2 (u * x) + 1 : ℕ) : ℝ) ≤ K * ℓ := by
    have h := Real.natLog_le_logb (u * x) 2
    rw [Real.logb, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h
    have hh : (Real.log u + ℓ) / Real.log 2 ≤ 2 * (Real.log u + ℓ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    push_cast
    nlinarith
  have hApow : ((Nat.log 2 (u * x) + 1 : ℕ) : ℝ) ^ z ≤ (K * ℓ) ^ z :=
    pow_le_pow_left₀ (by positivity) hA z
  -- bound on `π`
  have hpi : (Nat.primeCounting (u * x) : ℝ) ≤ 2 * Real.log 4 * (u * x) / ℓ + Real.sqrt (u * x) := by
    have h := Chebyshev.pi_le_log4_mul_div hux
    have e : ⌊(u : ℝ) * x⌋₊ = u * x := by rw [← Nat.cast_mul, Nat.floor_natCast]
    rw [e] at h
    have hy : 0 ≤ (u : ℝ) * x := by positivity
    have hls : Real.log (Real.sqrt ((u : ℝ) * x)) = (Real.log u + ℓ) / 2 := by
      rw [Real.log_sqrt hy, Real.log_mul (by positivity) (by positivity)]
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hd : Real.log 4 * ((u : ℝ) * x) / Real.log (Real.sqrt ((u : ℝ) * x))
        ≤ 2 * Real.log 4 * ((u : ℝ) * x) / ℓ := by
      rw [hls, div_le_div_iff₀ (by linarith) hℓ0]
      have := mul_nonneg (mul_nonneg hl4 hy) hlu
      nlinarith
    linarith
  have hl4v : Real.log 4 < 1.3862943616 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hπℓ : ℓ * (Nat.primeCounting (u * x) : ℝ) ≤ 2 * Real.log 4 * (u * x) + Real.sqrt (u * x) * ℓ := by
    calc ℓ * (Nat.primeCounting (u * x) : ℝ)
        ≤ ℓ * (2 * Real.log 4 * (u * x) / ℓ + Real.sqrt (u * x)) :=
          mul_le_mul_of_nonneg_left hpi hℓ0.le
      _ = 2 * Real.log 4 * (u * x) + Real.sqrt (u * x) * ℓ := by field_simp
  have hCr : (C.card : ℝ) ≤ ((Nat.log 2 (u * x) + 1 : ℕ) : ℝ) ^ z + 4 * u * (Nat.primeCounting (u * x) : ℝ) := by
    have := hCc
    have h' : (C.card : ℝ) ≤ (((Nat.log 2 (u * x) + 1) ^ z + u * 4 * Nat.primeCounting (u * x) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have hπ0 : (0 : ℝ) ≤ (Nat.primeCounting (u * x) : ℝ) := by positivity
  have hs0 : 0 ≤ Real.sqrt ((u : ℝ) * x) := Real.sqrt_nonneg _
  have hmain : δ * C.card ≤ S.card := by
    refine le_trans ?_ h3
    rw [le_div_iff₀ (by positivity)]
    have e1 : δ * (C.card : ℝ) * (4 * ℓ) ≤ 4 * δ * (((Nat.log 2 (u * x) + 1 : ℕ) : ℝ) ^ z * ℓ)
        + 16 * δ * u * (ℓ * Nat.primeCounting (u * x)) := by
      have := mul_le_mul_of_nonneg_left hCr (by positivity : 0 ≤ δ * (4 * ℓ))
      calc δ * (C.card : ℝ) * (4 * ℓ) = δ * (4 * ℓ) * C.card := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have e2 : 4 * δ * (((Nat.log 2 (u * x) + 1 : ℕ) : ℝ) ^ z * ℓ) ≤ 4 * δ * ((1 / 4) * x) := by
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hApow hℓ0.le).trans h1)
        (by positivity)
    have e3 : 16 * δ * u * (ℓ * Nat.primeCounting (u * x)) ≤
        16 * δ * u * (2 * Real.log 4 * (u * x) + Real.sqrt (u * x) * ℓ) := by
      gcongr
    have e4 : 16 * δ * u * (2 * Real.log 4 * (u * x) + Real.sqrt (u * x) * ℓ)
        = 32 * Real.log 4 * (δ * u * u) * x + 16 * (δ * u) * (Real.sqrt (u * x) * ℓ) := by ring
    have e5 : 32 * Real.log 4 * (δ * u * u) * x ≤ 32 * 1.3862943616 * (1 / 100) * x := by
      gcongr
    have e6 : 16 * (δ * u) * (Real.sqrt (u * x) * ℓ) ≤ 16 * (1 / 100) * ((1 / 4) * x) := by
      gcongr
    nlinarith
  have hcount : ((primorial z).totient : ℝ) * (C.card : ℝ) ≤ (primorial z : ℝ) * S.card := by
    have hP : (0 : ℝ) < primorial z := by exact_mod_cast primorial_pos z
    calc ((primorial z).totient : ℝ) * C.card ≤ (δ * primorial z) * C.card :=
          mul_le_mul_of_nonneg_right hz (by positivity)
      _ = primorial z * (δ * C.card) := by ring
      _ ≤ primorial z * S.card := mul_le_mul_of_nonneg_left hmain hP.le
  have hzx : z ≤ x / 4 := by omega
  obtain ⟨m, hxm, hmlt, hmrun⟩ := exists_run_of_count x z u hzx (by omega) hcount
  refine ⟨m, hxm, ?_, hmrun⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmle : (m : ℝ) ≤ ((x : ℝ) + 2) * 4 ^ x := by
    have h1 : (m : ℝ) ≤ (((x + 2) * primorial x : ℕ) : ℝ) := by exact_mod_cast hmlt.le
    have h2 : (primorial x : ℝ) ≤ 4 ^ x := by exact_mod_cast primorial_le_four_pow x
    push_cast at h1
    calc (m : ℝ) ≤ ((x : ℝ) + 2) * primorial x := h1
      _ ≤ ((x : ℝ) + 2) * 4 ^ x := by gcongr
  calc Real.log m ≤ Real.log (((x : ℝ) + 2) * 4 ^ x) := Real.log_le_log hm0 hmle
    _ = Real.log ((x : ℝ) + 2) + x * Real.log 4 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    _ ≤ 2 * x := by nlinarith

/-- Runs of `u * x` composites above some `m ∈ (x, 4^x·(x+2))`: Westzynthius–Erdős–Rankin sieve. -/
theorem exists_composite_run (u : ℕ) : ∀ᶠ x : ℕ in atTop,
    ∃ m : ℕ, x < m ∧ Real.log m ≤ 2 * x ∧ ∀ i ∈ Finset.Icc 1 (u * x), ¬ (m + i).Prime := by
  filter_upwards [exists_composite_run_pos (u + 1) (by omega)] with x hx
  obtain ⟨m, h1, h2, h3⟩ := hx
  refine ⟨m, h1, h2, fun i hi => h3 i ?_⟩
  rw [Finset.mem_Icc] at hi ⊢
  exact ⟨hi.1, hi.2.trans (Nat.mul_le_mul_right _ (by omega))⟩

end ErdosSwarm.Erdos5
