import ErdosSwarm.Erdos30Chebyshev

/-!
# Chebyshev bounds from factorial sums

Suppose `F(n)/n → E`. If `F(n) ≤ s*ψ(Dn)`, then `L*x ≤ ψ x` eventually for every
`L < E/(sD)`. If `s*(ψ(Dn) - ψ((D/K)n)) ≤ F(n)`, then `ψ x ≤ U*x` eventually for
every `U > K*E/((K-1)*s*D)`.

For Chebyshev's log factorial ratio `T(n)` at scale `30n`, suppose `T(n)/n → C`.
Rounding `x/30` down gives the eventual lower bound `L*x ≤ ψ x` for every `L < C/30`.
Rounding up in the recurrence `ψ (30n) ≤ T(n) + ψ (5n)` bounds the limit superior
`S` of `ψ x / x` by `C/30 + S/6`. This gives the upper slope `C/25`.
Counting the second interval at scale `210n` gives
`S ≤ C/30 + S/6 − (C/30)/7 + S/10`, improving the upper slope to `3C/77`.
The Stirling limit in `ErdosSwarm.Erdos30Stirling` supplies `C` for the prime-power
interval argument in Erdős Problem 30.
-/

namespace ErdosSwarm.Erdos30

open Chebyshev Filter

/-- Transfer the scaled sequence limit to a rounded real argument. -/
private theorem tendsto_scaled_div_rounded {F : ℕ → ℝ} {E s D : ℝ} {n : ℝ → ℕ}
    (hF : Tendsto (fun k : ℕ => F k / k) atTop (nhds E))
    (hn : Tendsto n atTop atTop)
    (hscale : Tendsto (fun x => (n x : ℝ) / x) atTop (nhds (1 / D))) :
    Tendsto (fun x => F (n x) / s / x) atTop (nhds (E / (s * D))) := by
  rw [div_mul_eq_div_div_swap, div_eq_mul_one_div E D]
  refine (((hF.comp hn).mul hscale).div_const s).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with x hx
  change (F (n x) / (n x : ℝ) * ((n x : ℝ) / x)) / s = F (n x) / s / x
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hx.ne'), div_right_comm]

/-- Rounding down transfers `F(n) ≤ s ψ(Dn)` to every lower slope below `E/(sD)`. -/
theorem eventually_mul_le_psi_of_le_mul_psi {D : ℕ} {s E L : ℝ} {F : ℕ → ℝ}
    (hD : 0 < D) (hs : 0 < s) (hF : Tendsto (fun n : ℕ => F n / n) atTop (nhds E))
    (hbound : ∀ n : ℕ, F n ≤ s * ψ ((D : ℝ) * n)) (hL : L < E / (s * D)) :
    ∀ᶠ x : ℝ in atTop, L * x ≤ ψ x := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hinv := one_div_pos.mpr hD'
  let n (x : ℝ) := ⌊(1 / (D : ℝ)) * x⌋₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hinv)
  have hlim := tendsto_scaled_div_rounded (s := s) hF hn (tendsto_nat_floor_mul_div_atTop hinv.le)
  filter_upwards [hlim.eventually_const_lt hL, eventually_gt_atTop (0 : ℝ)] with x hlow hx
  have hfloor : (n x : ℝ) ≤ x / D := by
    simpa only [n, div_mul_eq_mul_div, one_mul] using
      Nat.floor_le (show 0 ≤ 1 / (D : ℝ) * x from mul_nonneg hinv.le hx.le)
  calc L * x ≤ F (n x) / s := ((lt_div_iff₀ hx).mp hlow).le
    _ ≤ ψ ((D : ℝ) * n x) := (div_le_iff₀' hs).mpr (hbound (n x))
    _ ≤ ψ x := psi_mono ((le_div_iff₀' hD').mp hfloor)

/-- Every slope below `C/30` is an eventual lower bound for `ψ` on the real line. -/
theorem eventually_mul_le_psi {C L : ℝ}
    (hT : Tendsto (fun n : ℕ => chebyshevLogRatio n / (n : ℝ)) atTop (nhds C))
    (hL : L < C / 30) : ∀ᶠ x : ℝ in atTop, L * x ≤ ψ x := by
  exact eventually_mul_le_psi_of_le_mul_psi (D := 30) (s := 1) (by decide) zero_lt_one hT
    (by simpa using chebyshevLogRatio_le_psi) (by simpa using hL)

private theorem eventually_psi_le_mul_of_limsup_lt {V : ℝ}
    (hV : limsup (fun x : ℝ => ψ x / x) atTop < V) : ∀ᶠ x : ℝ in atTop, ψ x ≤ V * x := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ψ x / x) := by
    apply isBoundedUnder_of_eventually_le (a := Real.log 4 + 4)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_le_iff₀ hx).mpr (psi_le_const_mul_self hx.le)
  filter_upwards [eventually_lt_of_limsup_lt hV hbdd, eventually_gt_atTop (0 : ℝ)] with x h hx
  exact ((div_lt_iff₀ hx).mp h).le

private theorem isCoboundedUnder_psi_div :
    IsCoboundedUnder (· ≤ ·) atTop (fun x : ℝ => ψ x / x) := by
  apply isCoboundedUnder_le_of_eventually_le atTop (x := 0)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact div_nonneg (psi_nonneg x) hx

/-- Rounding up in `s (ψ(Dn) - ψ((D/K)n)) ≤ F(n)` gives the eventual upper slope
`U` whenever `K E / ((K-1)sD) < U`. -/
theorem eventually_psi_le_mul_of_mul_psi_sub_le {D K : ℕ} {s E U : ℝ} {F : ℕ → ℝ}
    (hK : 1 < K) (hKD : K ≤ D) (hdvd : K ∣ D) (hs : 0 < s)
    (hF : Tendsto (fun n : ℕ => F n / n) atTop (nhds E))
    (hbound : ∀ n : ℕ, s * (ψ ((D : ℝ) * n) - ψ ((D / K : ℕ) * (n : ℝ))) ≤ F n)
    (hU : (K : ℝ) * E / (((K : ℝ) - 1) * s * D) < U) :
    ∀ᶠ x : ℝ in atTop, ψ x ≤ U * x := by
  have hK' : (1 : ℝ) < K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans hK'
  have hD : (0 : ℝ) < D := hKpos.trans_le (by exact_mod_cast hKD)
  have hinv := one_div_pos.mpr hD
  let f (x : ℝ) := ψ x / x
  let S := limsup f atTop
  let n (x : ℝ) := ⌈(1 / (D : ℝ)) * x⌉₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hinv)
  have hscale : Tendsto (fun x => (n x : ℝ) / x) atTop (nhds (1 / (D : ℝ))) :=
    tendsto_nat_ceil_mul_div_atTop hinv.le
  have hsmallArg : Tendsto (fun x => (D / K : ℕ) * (n x : ℝ)) atTop atTop := by
    have hpos := Nat.div_pos hKD (zero_lt_one.trans hK)
    exact (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by exact_mod_cast hpos)
  have step (V : ℝ) (hV : S < V) : S ≤ E / (s * D) + V / K := by
    have hlim := (tendsto_scaled_div_rounded (s := s) hF hn hscale).add
      (hscale.const_mul (V * (D / K : ℕ)))
    have hle : f ≤ᶠ[atTop] (fun x =>
        F (n x) / s / x + (V * (D / K : ℕ)) * ((n x : ℝ) / x)) := by
      filter_upwards [hsmallArg.eventually (eventually_psi_le_mul_of_limsup_lt hV),
        eventually_gt_atTop (0 : ℝ)] with x hsmall hx
      have hceil : x / D ≤ (n x : ℝ) := by
        simpa only [n, div_mul_eq_mul_div, one_mul] using Nat.le_ceil (1 / (D : ℝ) * x)
      have hrec := (le_div_iff₀' hs).mpr (hbound (n x))
      dsimp [f]
      rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hx]
      linarith only [psi_mono ((div_le_iff₀' hD).mp hceil), hrec, hsmall]
    calc S ≤ _ := limsup_le_limsup hle isCoboundedUnder_psi_div hlim.isBoundedUnder_le
      _ = E / (s * D) + (V * (D / K : ℕ)) * (1 / (D : ℝ)) := hlim.limsup_eq
      _ = _ := by
        rw [Nat.cast_div hdvd hKpos.ne']
        field_simp
  have hfixed : (K : ℝ) * (S - E / (s * D)) ≤ S := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro V hV
    apply (le_div_iff₀' hKpos).mp
    linarith only [step V hV]
  have hS : S ≤ (K : ℝ) * E / (((K : ℝ) - 1) * s * D) := calc
    S ≤ ((K : ℝ) * (E / (s * D))) / ((K : ℝ) - 1) := by
      apply (le_div_iff₀ (sub_pos.mpr hK')).mpr
      linarith only [hfixed]
    _ = _ := by
      rw [← mul_div_assoc, div_div]
      ring_nf
  exact eventually_psi_le_mul_of_limsup_lt (hS.trans_lt hU)

/-- Every slope above `C/25` is an eventual upper bound for `ψ` on the real line. -/
theorem eventually_psi_le_mul {C U : ℝ}
    (hT : Tendsto (fun n : ℕ => chebyshevLogRatio n / (n : ℝ)) atTop (nhds C))
    (hU : C / 25 < U) : ∀ᶠ x : ℝ in atTop, ψ x ≤ U * x := by
  apply eventually_psi_le_mul_of_mul_psi_sub_le (D := 30) (K := 6) (s := 1)
    (by decide) (by decide) (by decide) zero_lt_one hT
  · simpa using psi_sub_le_chebyshevLogRatio
  · convert hU using 1
    norm_num
    ring

/-- Counting both intervals in the factorial ratio makes every slope above `3C/77`
an eventual upper bound for `ψ`. -/
theorem eventually_psi_le_mul_of_two_intervals {C U : ℝ}
    (hT : Tendsto (fun n : ℕ => chebyshevLogRatio n / (n : ℝ)) atTop (nhds C))
    (hU : 3 * C / 77 < U) : ∀ᶠ x : ℝ in atTop, ψ x ≤ U * x := by
  let f (x : ℝ) := ψ x / x
  let S := limsup f atTop
  let n (x : ℝ) := ⌈(1 / 210 : ℝ) * x⌉₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 210))
  have hscale : Tendsto (fun x => (n x : ℝ) / x) atTop (nhds (1 / 210)) :=
    tendsto_nat_ceil_mul_div_atTop (by norm_num)
  have hseven : Tendsto (fun x => 7 * n x) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_mul_of_pos_left (n x) (by decide : 0 < 7)) hn
  have hsevenScale : Tendsto (fun x => ((7 * n x : ℕ) : ℝ) / x) atTop (nhds (1 / 30)) := by
    convert hscale.const_mul 7 using 1
    · ext x
      push_cast
      ring
    · norm_num
  have hratio := tendsto_scaled_div_rounded (s := 1) hT hseven hsevenScale
  simp only [div_one, one_mul] at hratio
  have harg (a : ℝ) (ha : 0 < a) : Tendsto (fun x => a * (n x : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop ha
  have step (V L : ℝ) (hV : S < V) (hL : L < C / 30) :
      S ≤ C / 30 + V / 6 - L / 7 + V / 10 := by
    have hupper := eventually_psi_le_mul_of_limsup_lt hV
    have hlower := eventually_mul_le_psi hT hL
    have hlim := hratio.add (hscale.const_mul (56 * V - 30 * L))
    have hle : f ≤ᶠ[atTop] (fun x =>
        chebyshevLogRatio (7 * n x) / x + (56 * V - 30 * L) * ((n x : ℝ) / x)) := by
      filter_upwards [(harg 35 (by norm_num)).eventually hupper,
        (harg 30 (by norm_num)).eventually hlower, (harg 21 (by norm_num)).eventually hupper,
        eventually_gt_atTop (0 : ℝ)] with x h35 h30 h21 hx
      have hceil : x ≤ 210 * (n x : ℝ) := by
        dsimp [n]
        linarith only [Nat.le_ceil ((1 / 210 : ℝ) * x)]
      dsimp [f]
      rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hx]
      linarith only [psi_mono hceil, psi_sub_add_psi_sub_le_chebyshevLogRatio (n x), h35, h30, h21]
    calc S ≤ _ := limsup_le_limsup hle isCoboundedUnder_psi_div hlim.isBoundedUnder_le
      _ = C / 30 + (56 * V - 30 * L) * (1 / 210) := hlim.limsup_eq
      _ = _ := by ring
  have hS : S ≤ 3 * C / 77 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    linarith only [step (S + ε) (C / 30 - ε) (lt_add_of_pos_right _ hε) (sub_lt_self _ hε), hε]
  exact eventually_psi_le_mul_of_limsup_lt (hS.trans_lt hU)

/- The two real-argument estimates for the factorial certificate at scale 27720. -/
example {F : ℕ → ℝ} {E L : ℝ} (hF : Tendsto (fun n : ℕ => F n / n) atTop (nhds E))
    (hbound : ∀ n : ℕ, F n ≤ 15 * ψ (27720 * (n : ℝ))) (hL : L < E / (15 * 27720)) :
    ∀ᶠ x : ℝ in atTop, L * x ≤ ψ x :=
  eventually_mul_le_psi_of_le_mul_psi (D := 27720) (s := 15) (by decide) (by norm_num)
    hF hbound hL

example {F : ℕ → ℝ} {E U : ℝ} (hF : Tendsto (fun n : ℕ => F n / n) atTop (nhds E))
    (hbound : ∀ n : ℕ, 58 * (ψ (27720 * (n : ℝ)) - ψ (308 * (n : ℝ))) ≤ F n)
    (hU : 90 * E / (89 * 58 * 27720) < U) : ∀ᶠ x : ℝ in atTop, ψ x ≤ U * x := by
  apply eventually_psi_le_mul_of_mul_psi_sub_le (D := 27720) (K := 90) (s := 58)
    (by decide) (by decide) (by decide) (by norm_num) hF hbound
  simpa only [Nat.cast_ofNat, show (90 : ℝ) - 1 = 89 by norm_num] using hU

end ErdosSwarm.Erdos30
