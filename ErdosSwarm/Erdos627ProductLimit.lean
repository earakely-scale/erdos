import ErdosSwarm.Erdos627Limsup
import ErdosSwarm.Erdos627RamseyProduct

/-!
# Erdős problem 627: the limit question is a question about the minimum Ramsey product

Let `f(n)` be the maximum of `χ(G)/ω(G)` over graphs on `n` vertices and let `P(n)` be the
least product `a*b` with `n < R(a+1,b+1)` (`ramseyProduct`). We prove that the normalised ratio
`f(n)/(n/log₂² n)` and the pure Ramsey sequence `log₂² n / P(n)` have the same liminf, the same
limsup, and the same limits: one converges to `L` exactly when the other does.

The proof uses the finite bounds `n/P(n) ≤ f(n) ≤ n/P(m) + m`. The lower bound gives
`log₂² n / P(n) ≤ f(n)/(n/log₂² n)`. The upper bound with `m = ⌊n / log₂³ n⌋` (for the limsup),
or with `n = m ⌈log₂ m⌉³` (for the liminf), costs a factor `(log₂ n / log₂ m)² → 1` and an
additive error `m log₂² n / n → 0`.

This is a reduction. Whether the limit in Erdős problem 627 exists remains open.
-/

namespace ErdosSwarm.Erdos627

open Filter Real SimpleGraph
open _root_.Erdos627 (maxChromaticCliqueRatio)
open scoped Topology

local notation "ratio" =>
  (fun n : ℕ => maxChromaticCliqueRatio n / ((n : ℝ) / logb 2 n ^ 2))

local notation "pratio" =>
  (fun n : ℕ => logb 2 (n : ℝ) ^ 2 / (ramseyProduct n : ℝ))

private theorem one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ logb 2 (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
  rwa [Real.logb_self_eq_one (by norm_num)] at h

private theorem pratio_nonneg (n : ℕ) : 0 ≤ logb 2 (n : ℝ) ^ 2 / (ramseyProduct n : ℝ) := by
  positivity

/-- The lower finite bound, normalised: `log₂² n / P(n) ≤ f(n)/(n/log₂² n)` for `n ≥ 2`. -/
private theorem pratio_le_ratio {n : ℕ} (hn : 2 ≤ n) :
    logb 2 (n : ℝ) ^ 2 / (ramseyProduct n : ℝ) ≤
      maxChromaticCliqueRatio n / ((n : ℝ) / logb 2 n ^ 2) := by
  have hl := one_le_logb_two hn
  have hl0 : 0 < logb 2 (n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP : (0 : ℝ) < ramseyProduct n := by exact_mod_cast ramseyProduct_pos (by omega : 0 < n)
  have hd : 0 < (n : ℝ) / logb 2 n ^ 2 := by positivity
  calc logb 2 (n : ℝ) ^ 2 / (ramseyProduct n : ℝ)
      = ((n : ℝ) / ramseyProduct n) / ((n : ℝ) / logb 2 n ^ 2) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (div_ramseyProduct_le_maxChromaticCliqueRatio n) hd.le

/-- The upper finite bound, normalised. -/
private theorem ratio_le_pratio_mul_add {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    maxChromaticCliqueRatio n / ((n : ℝ) / logb 2 n ^ 2) ≤
      logb 2 (m : ℝ) ^ 2 / (ramseyProduct m : ℝ) * (logb 2 (n : ℝ) / logb 2 (m : ℝ)) ^ 2 +
        (m : ℝ) * logb 2 (n : ℝ) ^ 2 / n := by
  have hlm := one_le_logb_two hm
  have hln := one_le_logb_two hn
  have hlm0 : 0 < logb 2 (m : ℝ) := by linarith
  have hln0 : 0 < logb 2 (n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP : (0 : ℝ) < ramseyProduct m := by exact_mod_cast ramseyProduct_pos (by omega : 0 < m)
  have hd : 0 < (n : ℝ) / logb 2 n ^ 2 := by positivity
  calc maxChromaticCliqueRatio n / ((n : ℝ) / logb 2 n ^ 2)
      ≤ ((n : ℝ) / ramseyProduct m + m) / ((n : ℝ) / logb 2 n ^ 2) :=
        div_le_div_of_nonneg_right
          (maxChromaticCliqueRatio_le_div_ramseyProduct_add n m (by omega)) hd.le
    _ = _ := by field_simp

private theorem eventually_pratio_le_ratio : ∀ᶠ n in atTop, pratio n ≤ ratio n :=
  (eventually_ge_atTop 2).mono fun _ hn => pratio_le_ratio hn

private theorem eventually_ratio_le_five : ∀ᶠ n in atTop, ratio n ≤ 5 := by
  filter_upwards [upper 1 one_pos, eventually_pos_div_logb_sq] with n hu hn
  rw [div_le_iff₀ hn]
  linarith

private theorem ratio_bdd_le : IsBoundedUnder (· ≤ ·) atTop ratio :=
  isBoundedUnder_of_eventually_le eventually_ratio_le_five

private theorem ratio_bdd_ge : IsBoundedUnder (· ≥ ·) atTop ratio :=
  isBoundedUnder_of_eventually_ge (a := 0)
    (eventually_pratio_le_ratio.mono fun n hn => (pratio_nonneg n).trans hn)

private theorem pratio_bdd_le : IsBoundedUnder (· ≤ ·) atTop pratio :=
  isBoundedUnder_of_eventually_le (a := 5)
    ((eventually_pratio_le_ratio.and eventually_ratio_le_five).mono fun _ hn => hn.1.trans hn.2)

private theorem pratio_bdd_ge : IsBoundedUnder (· ≥ ·) atTop pratio :=
  isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall pratio_nonneg)

private theorem tendsto_one_div_logb :
    Tendsto (fun n : ℕ => 1 / logb 2 (n : ℝ)) atTop (𝓝 0) :=
  ((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_div_atTop 1

/-- If `a ≤ b ≤ 2 a (log₂ b + 1)³` along a filter where `a → ∞`, then `log₂ b / log₂ a → 1`. -/
private theorem tendsto_logb_div_logb {α : Type*} {l : Filter α} {a b : α → ℕ}
    (ha : Tendsto a l atTop) (hab : ∀ᶠ i in l, a i ≤ b i)
    (hba : ∀ᶠ i in l, (b i : ℝ) ≤ 2 * a i * (logb 2 (b i : ℝ) + 1) ^ 3) :
    Tendsto (fun i => logb 2 (b i : ℝ) / logb 2 (a i : ℝ)) l (𝓝 1) := by
  have hψ : Tendsto (fun t : ℝ => 1 - (4 + 3 * logb 2 t) / t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => 4 / t) atTop (𝓝 0) := tendsto_id.const_div_atTop 4
    have h2 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have base := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.add (h2.const_mul (3 / Real.log 2)))
    rw [show (1 : ℝ) - (0 + 3 / Real.log 2 * 0) = 1 by ring] at base
    refine base.congr fun t => ?_
    rw [← Real.log_div_log]
    ring
  have hz : Tendsto (fun i => logb 2 (a i : ℝ)) l atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp ha)
  have hyz : ∀ᶠ i in l, logb 2 (a i : ℝ) ≤ logb 2 (b i : ℝ) := by
    filter_upwards [hab, ha.eventually_ge_atTop 1] with i hi h1
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h1) (by exact_mod_cast hi)
  have hy : Tendsto (fun i => logb 2 (b i : ℝ)) l atTop := tendsto_atTop_mono' l hyz hz
  have hinv : Tendsto (fun i => logb 2 (a i : ℝ) / logb 2 (b i : ℝ)) l (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hψ.comp hy) tendsto_const_nhds ?_ ?_
    · filter_upwards [hab, hba, ha.eventually_ge_atTop 2, hyz] with i hi hbi h2 hzy
      have hz1 := one_le_logb_two h2
      have ha0 : (0 : ℝ) < a i := by exact_mod_cast (by omega : 0 < a i)
      have hb0 : (0 : ℝ) < b i := by exact_mod_cast (by omega : 0 < b i)
      have hy1 : 1 ≤ logb 2 (b i : ℝ) := hz1.trans hzy
      have hy0 : 0 < logb 2 (b i : ℝ) := by linarith
      have hlog : logb 2 (b i : ℝ) ≤
          1 + logb 2 (a i : ℝ) + 3 * logb 2 (logb 2 (b i : ℝ) + 1) := by
        have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hb0 hbi
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by norm_num) ha0.ne', Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)] at h
        exact_mod_cast h
      have hlog2 : logb 2 (logb 2 (b i : ℝ) + 1) ≤ 1 + logb 2 (logb 2 (b i : ℝ)) := by
        have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
          (by linarith : 0 < logb 2 (b i : ℝ) + 1)
          (by linarith : logb 2 (b i : ℝ) + 1 ≤ 2 * logb 2 (b i : ℝ))
        rwa [Real.logb_mul (by norm_num) hy0.ne', Real.logb_self_eq_one (by norm_num)] at h
      change 1 - (4 + 3 * logb 2 (logb 2 (b i : ℝ))) / logb 2 (b i : ℝ) ≤
        logb 2 (a i : ℝ) / logb 2 (b i : ℝ)
      rw [le_div_iff₀ hy0, sub_mul, div_mul_cancel₀ _ hy0.ne']
      linarith
    · filter_upwards [hyz, hy.eventually_gt_atTop 0] with i hzy hy0
      exact (div_le_one hy0).mpr hzy
  simpa only [inv_div, inv_one] using hinv.inv₀ one_ne_zero

/-- The transfer step: along index pairs `(a, b)` with `log₂ b / log₂ a → 1` and
`a log₂² b / b → 0`, a bound on the Ramsey sequence at `a` gives a bound on the ratio at `b`. -/
private theorem eventually_ratio_lt_of_pratio_le {α : Type*} {l : Filter α} {a b : α → ℕ}
    (ha : Tendsto a l atTop) (hab : ∀ᶠ i in l, a i ≤ b i)
    (hr : Tendsto (fun i => logb 2 (b i : ℝ) / logb 2 (a i : ℝ)) l (𝓝 1))
    (he : Tendsto (fun i => (a i : ℝ) * logb 2 (b i : ℝ) ^ 2 / (b i : ℝ)) l (𝓝 0))
    {c c' : ℝ} (hcc' : c < c') :
    ∀ᶠ i in l, logb 2 (a i : ℝ) ^ 2 / (ramseyProduct (a i) : ℝ) ≤ c →
      maxChromaticCliqueRatio (b i) / ((b i : ℝ) / logb 2 (b i : ℝ) ^ 2) < c' := by
  have hlim := ((hr.pow 2).const_mul c).add he
  rw [show c * (1 : ℝ) ^ 2 + 0 = c by ring] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hcc'), hab, ha.eventually_ge_atTop 2]
    with i hi hab h2 hc
  have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg (logb 2 (b i : ℝ) / logb 2 (a i : ℝ)))
  exact (ratio_le_pratio_mul_add h2 (h2.trans hab)).trans_lt (by linarith)

private theorem tendsto_div_logb_cube_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) / logb 2 (n : ℝ) ^ 3) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hlog := Real.log_pos hx
    exact Set.mem_Ioi.mpr (by positivity)
  have h2 : Tendsto (fun x : ℝ => x / logb 2 x ^ 3) atTop atTop := by
    refine (Tendsto.const_mul_atTop (pow_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) 3)
      h1.inv_tendsto_nhdsGT_zero).congr fun x => ?_
    rw [← Real.log_div_log, Pi.inv_apply, inv_div, div_pow, div_div_eq_mul_div]
    ring
  exact h2.comp tendsto_natCast_atTop_atTop

/-- The cutoff used for the limsup: `m = ⌊n / log₂³ n⌋`. -/
private noncomputable def shrink (n : ℕ) : ℕ := ⌊(n : ℝ) / logb 2 (n : ℝ) ^ 3⌋₊

/-- The index used for the liminf: `n = m ⌈log₂ m⌉³`. -/
private noncomputable def stretch (m : ℕ) : ℕ := m * ⌈logb 2 (m : ℝ)⌉₊ ^ 3

private theorem limsup_ratio_le_limsup_pratio : limsup ratio atTop ≤ limsup pratio atTop := by
  have ha : Tendsto shrink atTop atTop :=
    tendsto_nat_floor_atTop.comp tendsto_div_logb_cube_atTop
  have hax : ∀ n : ℕ, 2 ≤ n → (shrink n : ℝ) * logb 2 (n : ℝ) ^ 3 ≤ n := by
    intro n hn
    have hl0 : 0 < logb 2 (n : ℝ) := by linarith [one_le_logb_two hn]
    have h : (shrink n : ℝ) ≤ (n : ℝ) / logb 2 (n : ℝ) ^ 3 := Nat.floor_le (by positivity)
    rwa [le_div_iff₀ (by positivity)] at h
  have hab : ∀ᶠ n : ℕ in atTop, shrink n ≤ n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg n) (one_le_pow₀ (one_le_logb_two hn)))
  have hba : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ 2 * shrink n * (logb 2 (n : ℝ) + 1) ^ 3 := by
    filter_upwards [eventually_ge_atTop 2, ha.eventually_ge_atTop 1] with n hn h1
    have hl0 : 0 < logb 2 (n : ℝ) := by linarith [one_le_logb_two hn]
    have h1' : (1 : ℝ) ≤ shrink n := by exact_mod_cast h1
    have hlt : (n : ℝ) / logb 2 (n : ℝ) ^ 3 < shrink n + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at hlt
    calc (n : ℝ) ≤ (shrink n + 1) * logb 2 (n : ℝ) ^ 3 := hlt.le
      _ ≤ (2 * shrink n) * (logb 2 (n : ℝ) + 1) ^ 3 := by gcongr <;> linarith
  have hr : Tendsto (fun n : ℕ => logb 2 (n : ℝ) / logb 2 (shrink n : ℝ)) atTop (𝓝 1) :=
    tendsto_logb_div_logb (b := fun n => n) ha hab hba
  have he : Tendsto (fun n : ℕ => (shrink n : ℝ) * logb 2 (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_one_div_logb
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl0 : 0 < logb 2 (n : ℝ) := by linarith [one_le_logb_two hn]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ hn0 hl0]
    calc (shrink n : ℝ) * logb 2 (n : ℝ) ^ 2 * logb 2 (n : ℝ)
        = (shrink n : ℝ) * logb 2 (n : ℝ) ^ 3 := by ring
      _ ≤ (n : ℝ) := hax n hn
      _ = 1 * (n : ℝ) := (one_mul _).symm
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc' => ?_
  obtain ⟨c, hc1, hc2⟩ := exists_between hc'
  have hev : ∀ᶠ m in atTop, pratio m < c := eventually_lt_of_limsup_lt hc1 pratio_bdd_le
  have hT := eventually_ratio_lt_of_pratio_le (b := fun n => n) ha hab hr he hc2
  exact limsup_le_of_le ratio_bdd_ge.isCoboundedUnder_le
    (((ha.eventually hev).and hT).mono fun n hn => (hn.2 hn.1.le).le)

private theorem liminf_ratio_le_liminf_pratio : liminf ratio atTop ≤ liminf pratio atTop := by
  have hcast : ∀ m : ℕ, (stretch m : ℝ) = m * (⌈logb 2 (m : ℝ)⌉₊ : ℝ) ^ 3 := by
    intro m
    simp [stretch]
  have hab : ∀ᶠ m : ℕ in atTop, m ≤ stretch m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact Nat.le_mul_of_pos_right m
      (pow_pos (Nat.one_le_ceil_iff.mpr (by linarith [one_le_logb_two hm])) 3)
  have hb_top : Tendsto stretch atTop atTop := tendsto_atTop_mono' atTop hab tendsto_id
  have hmono : ∀ᶠ m : ℕ in atTop, logb 2 (m : ℝ) ≤ logb 2 (stretch m : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hab] with m hm hmb
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < m))
      (by exact_mod_cast hmb)
  have hba : ∀ᶠ m : ℕ in atTop,
      (stretch m : ℝ) ≤ 2 * m * (logb 2 (stretch m : ℝ) + 1) ^ 3 := by
    filter_upwards [eventually_ge_atTop 2, hmono] with m hm hmb
    have hl := one_le_logb_two hm
    have hc : (⌈logb 2 (m : ℝ)⌉₊ : ℝ) ≤ logb 2 (stretch m : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
    have hX : 0 ≤ (m : ℝ) * (logb 2 (stretch m : ℝ) + 1) ^ 3 :=
      mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (by linarith) 3)
    calc (stretch m : ℝ) = m * (⌈logb 2 (m : ℝ)⌉₊ : ℝ) ^ 3 := hcast m
      _ ≤ m * (logb 2 (stretch m : ℝ) + 1) ^ 3 := by gcongr
      _ ≤ 2 * m * (logb 2 (stretch m : ℝ) + 1) ^ 3 := by linarith
  have hr : Tendsto (fun m : ℕ => logb 2 (stretch m : ℝ) / logb 2 (m : ℝ)) atTop (𝓝 1) :=
    tendsto_logb_div_logb (a := fun m => m) tendsto_id hab hba
  have he : Tendsto (fun m : ℕ => (m : ℝ) * logb 2 (stretch m : ℝ) ^ 2 / (stretch m : ℝ))
      atTop (𝓝 0) := by
    have hprod := (hr.pow 2).mul tendsto_one_div_logb
    rw [show (1 : ℝ) ^ 2 * 0 = 0 by ring] at hprod
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (Eventually.of_forall fun m => by positivity) ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hl0 : 0 < logb 2 (m : ℝ) := by linarith [one_le_logb_two hm]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hc : logb 2 (m : ℝ) ≤ ⌈logb 2 (m : ℝ)⌉₊ := Nat.le_ceil _
    have hc0 : (0 : ℝ) < ⌈logb 2 (m : ℝ)⌉₊ := hl0.trans_le hc
    change (m : ℝ) * logb 2 (stretch m : ℝ) ^ 2 / (stretch m : ℝ) ≤
      (logb 2 (stretch m : ℝ) / logb 2 (m : ℝ)) ^ 2 * (1 / logb 2 (m : ℝ))
    generalize logb 2 (stretch m : ℝ) = Y
    rw [hcast]
    calc (m : ℝ) * Y ^ 2 / (m * (⌈logb 2 (m : ℝ)⌉₊ : ℝ) ^ 3)
        = Y ^ 2 / (⌈logb 2 (m : ℝ)⌉₊ : ℝ) ^ 3 := by field_simp
      _ ≤ Y ^ 2 / logb 2 (m : ℝ) ^ 3 := by gcongr
      _ = (Y / logb 2 (m : ℝ)) ^ 2 * (1 / logb 2 (m : ℝ)) := by field_simp
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc' => ?_
  obtain ⟨c, hc1, hc2⟩ := exists_between hc'
  have hfreq : ∃ᶠ m in atTop, pratio m < c :=
    frequently_lt_of_liminf_lt pratio_bdd_le.isCoboundedUnder_ge hc1
  have hT := eventually_ratio_lt_of_pratio_le (a := fun m => m) tendsto_id hab hr he hc2
  have h2 : ∃ᶠ m in atTop, ratio (stretch m) ≤ c' :=
    (hfreq.and_eventually hT).mono fun m hm => (hm.2 hm.1.le).le
  exact liminf_le_of_frequently_le (hb_top.frequently (p := fun n => ratio n ≤ c') h2)
    ratio_bdd_ge

/-- The liminf of the normalised chromatic-to-clique ratio `f(n)/(n/log₂² n)` equals the liminf
of `log₂² n / P(n)`, where `P = ramseyProduct` is the minimum Ramsey product. -/
theorem liminf_ratio_eq_liminf_ramseyProduct :
    liminf (fun n : ℕ => maxChromaticCliqueRatio n / ((n : ℝ) / logb 2 n ^ 2)) atTop =
      liminf (fun n : ℕ => logb 2 (n : ℝ) ^ 2 / (ramseyProduct n : ℝ)) atTop :=
  le_antisymm liminf_ratio_le_liminf_pratio
    (liminf_le_liminf eventually_pratio_le_ratio pratio_bdd_ge
      ratio_bdd_le.isCoboundedUnder_ge)

/-- The limsup of the normalised chromatic-to-clique ratio `f(n)/(n/log₂² n)` equals the limsup
of `log₂² n / P(n)`, where `P = ramseyProduct` is the minimum Ramsey product. -/
theorem limsup_ratio_eq_limsup_ramseyProduct :
    limsup (fun n : ℕ => maxChromaticCliqueRatio n / ((n : ℝ) / logb 2 n ^ 2)) atTop =
      limsup (fun n : ℕ => logb 2 (n : ℝ) ^ 2 / (ramseyProduct n : ℝ)) atTop :=
  le_antisymm limsup_ratio_le_limsup_pratio
    (limsup_le_limsup eventually_pratio_le_ratio pratio_bdd_ge.isCoboundedUnder_le
      ratio_bdd_le)

/-- The normalised ratio `f(n)/(n/log₂² n)` tends to `L` exactly when `log₂² n / P(n)` does.
Whether either limit exists remains open. -/
theorem tendsto_ratio_iff_tendsto_ramseyProduct (L : ℝ) :
    Tendsto (fun n : ℕ => maxChromaticCliqueRatio n / ((n : ℝ) / logb 2 n ^ 2)) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ => logb 2 (n : ℝ) ^ 2 / (ramseyProduct n : ℝ)) atTop (𝓝 L) := by
  constructor
  · intro h
    exact tendsto_of_liminf_eq_limsup
      (liminf_ratio_eq_liminf_ramseyProduct.symm.trans h.liminf_eq)
      (limsup_ratio_eq_limsup_ramseyProduct.symm.trans h.limsup_eq) pratio_bdd_le pratio_bdd_ge
  · intro h
    exact tendsto_of_liminf_eq_limsup
      (liminf_ratio_eq_liminf_ramseyProduct.trans h.liminf_eq)
      (limsup_ratio_eq_limsup_ramseyProduct.trans h.limsup_eq) ratio_bdd_le ratio_bdd_ge

/-- A reduction, not a resolution: the limit asked for in Erdős problem 627 exists exactly when
the pure Ramsey sequence `log₂² n / P(n)` converges. Neither side is proved here; the problem
remains open. -/
theorem erdos_627_iff_tendsto_ramseyProduct :
    (type_of% @_root_.Erdos627.erdos_627) ↔
      ∃ L : ℝ, Tendsto (fun n : ℕ => logb 2 (n : ℝ) ^ 2 / (ramseyProduct n : ℝ)) atTop (𝓝 L) :=
  exists_congr tendsto_ratio_iff_tendsto_ramseyProduct

end ErdosSwarm.Erdos627
