import ErdosSwarm.Erdos5ChebyshevOscillation

/-!
# Chebyshev's function in multiplicative intervals

Expanding the log factorial and removing its integer quotients estimates the sum of
`Λ n / n` with bounded absolute error. Finite summation by parts gives the same estimate for
the sum of `ψ(n) / (n (n + 1))`. On `(X, D X]` the harmonic weights have sum growing with
`log D`, uniformly in `X`. Their weighted average of `ψ(n) / n` therefore forces a lower
and an upper comparison with slope one in every such interval of sufficient width.
-/

open Filter Finset ArithmeticFunction Chebyshev
open scoped Topology

namespace ErdosSwarm.Erdos5

private noncomputable def psiSum (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, psi n / ((n : ℝ) * (n + 1))

private noncomputable def mangoldtSum (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, Λ n / (n : ℝ)

private theorem psiSum_eq (N : ℕ) :
    psiSum N = mangoldtSum N - psi N / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp [psiSum, mangoldtSum, psi_zero]
  | succ n ih =>
    have hstep : psi (↑(n + 1) : ℝ) = psi n + Λ (n + 1) := by
      simp only [psi, Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le n)]
    unfold psiSum mangoldtSum at ih ⊢
    rw [sum_Ioc_succ_top (Nat.zero_le n), sum_Ioc_succ_top (Nat.zero_le n), ih, hstep]
    push_cast
    field_simp
    ring

private theorem factorial_bounds_mangoldtSum (N : ℕ) :
    Real.log (N.factorial : ℝ) ≤ mangoldtSum N * N ∧
      mangoldtSum N * N ≤ Real.log (N.factorial : ℝ) + psi N := by
  rw [Erdos30.log_factorial_eq_sum (le_refl N)]
  simp only [mangoldtSum, sum_mul, psi, Nat.floor_natCast, ← sum_add_distrib]
  constructor
  · refine sum_le_sum fun d _ => ?_
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg
      _ = Λ d / (d : ℝ) * N := by ring
  · refine sum_le_sum fun d _ => ?_
    have hf := Nat.lt_floor_add_one ((N : ℝ) / d)
    rw [Nat.floor_div_eq_div] at hf
    calc Λ d / (d : ℝ) * N = Λ d * ((N : ℝ) / d) := by ring
      _ ≤ Λ d * (((N / d : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hf.le vonMangoldt_nonneg
      _ = _ := by ring

/-- The logarithm approximates the weighted sum of Chebyshev's function with a single
absolute error bound for all positive integer endpoints. -/
theorem exists_abs_sum_psi_div_sub_log_le :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Ioc 0 N, psi n / ((n : ℝ) * (n + 1))) - Real.log N| ≤ C := by
  obtain ⟨B, hB⟩ := Erdos30.tendsto_stirlingErr_div.abs.isBoundedUnder_le.bddAbove_range
  let A := Real.log 4 + 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨B + A + 1, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfac := Erdos30.log_factorial_mul_div 1 N (by decide) (by omega)
  simp at hfac
  have hB' := abs_le.mp (hB (Set.mem_range_self N))
  obtain ⟨hl, hu⟩ := factorial_bounds_mangoldtSum N
  have hψ := psi_le_const_mul_self hN'.le
  have hlow := (div_le_iff₀ hN').2 hl
  have hupp : mangoldtSum N ≤ Real.log (N.factorial : ℝ) / N + A := by
    calc mangoldtSum N ≤ (Real.log (N.factorial : ℝ) + A * N) / N :=
          (le_div_iff₀ hN').2 (hu.trans (add_le_add le_rfl hψ))
      _ = _ := by field_simp
  have hcorr : psi N / ((N : ℝ) + 1) ≤ A := by
    apply (div_le_iff₀ (by positivity)).2
    calc psi N ≤ A * N := hψ
      _ ≤ A * (N + 1) := by linarith
  change |psiSum N - Real.log N| ≤ _
  rw [psiSum_eq, abs_le]
  constructor <;> linarith [div_nonneg (psi_nonneg N) (show (0 : ℝ) ≤ N + 1 by positivity)]

private noncomputable def weightSum (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, 1 / ((n : ℝ) + 1)

private theorem weightSum_eq (N : ℕ) :
    weightSum N = (harmonic N : ℝ) - 1 + 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp [weightSum]
  | succ n ih =>
    unfold weightSum at ih ⊢
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih, harmonic_succ]
    push_cast
    ring

private theorem abs_weightSum_sub_log_le (N : ℕ) :
    |weightSum N - Real.log N| ≤ 1 := by
  have hlo : Real.log N ≤ (harmonic N : ℝ) := by
    simpa using log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
  have hhi := harmonic_le_one_add_log N
  have h₀ : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  have h₁ : 1 / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [weightSum_eq, abs_le]
  constructor <;> linarith

/-- For each tolerance there is a single dilation for which every positive integer window
`(X, D * X]` contains a lower witness and an upper witness for the slope of `ψ`. -/
theorem exists_mul_window_psi_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ X : ℕ, 1 ≤ X →
      (∃ n ∈ Ioc X (D * X), (1 - ε) * n ≤ psi n) ∧
      (∃ n ∈ Ioc X (D * X), psi n ≤ (1 + ε) * n) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_psi_div_sub_log_le
  have hψ (n : ℕ) (hn : 1 ≤ n) :
      -C ≤ psiSum n - Real.log n ∧ psiSum n - Real.log n ≤ C := abs_le.mp (hC n hn)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨D, hD, hscale⟩ := ((eventually_gt_atTop (1 : ℕ)).and
    (hlog.eventually_gt_atTop (2 + 2 * (C + 1) / ε))).exists
  change 2 + 2 * (C + 1) / ε < Real.log D at hscale
  refine ⟨D, hD, fun X hX => ?_⟩
  let Y := D * X
  have hXY : X ≤ Y := Nat.le_mul_of_pos_left X (by omega)
  have hY : 1 ≤ Y := hX.trans hXY
  have hlogY : Real.log Y = Real.log D + Real.log X := by
    rw [show (Y : ℝ) = (D : ℝ) * X by exact_mod_cast rfl, Real.log_mul] <;> positivity
  let S := ∑ n ∈ Ioc X Y, psi n / ((n : ℝ) * (n + 1))
  let W := ∑ n ∈ Ioc X Y, 1 / ((n : ℝ) + 1)
  have hS : psiSum X + S = psiSum Y := sum_Ioc_consecutive _ (Nat.zero_le X) hXY
  have hW : weightSum X + W = weightSum Y := sum_Ioc_consecutive _ (Nat.zero_le X) hXY
  obtain ⟨hloX, hhiX⟩ := hψ X hX
  obtain ⟨hloY, hhiY⟩ := hψ Y hY
  obtain ⟨hwloX, hwhiX⟩ := abs_le.mp (abs_weightSum_sub_log_le X)
  obtain ⟨hwloY, hwhiY⟩ := abs_le.mp (abs_weightSum_sub_log_le Y)
  have herr : |S - W| ≤ 2 * (C + 1) := by
    rw [abs_le]
    constructor <;> linarith
  have hlen : 2 * (C + 1) / ε < W := by linarith
  have hmargin : 2 * (C + 1) < W * ε := (div_lt_iff₀ hε).mp hlen
  have hpos {n : ℕ} (hn : n ∈ Ioc X Y) : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le X) (mem_Ioc.mp hn).1)
  constructor
  · by_contra! h
    have hs : S ≤ (1 - ε) * W := by
      dsimp only [S, W]
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [← div_div, mul_one_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (hpos hn)).2 (h n hn).le) (by positivity)
    linarith only [hs, (abs_le.mp herr).1, hmargin]
  · by_contra! h
    have hs : (1 + ε) * W ≤ S := by
      dsimp only [S, W]
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [← div_div, mul_one_div]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ (hpos hn)).2 (h n hn).le) (by positivity)
    linarith only [hs, (abs_le.mp herr).2, hmargin]

end ErdosSwarm.Erdos5
