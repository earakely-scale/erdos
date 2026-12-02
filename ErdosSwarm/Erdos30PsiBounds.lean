import ErdosSwarm.Erdos30Chebyshev

/-!
# Chebyshev bounds from the factorial ratio

Suppose the log factorial ratio `T(n)` at scale `30n`, divided by `n`, tends to `C`.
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

/-- Transfer the limit from the integer index to the real argument after rounding. -/
private theorem tendsto_chebyshevLogRatio_rounded {C : ℝ} {n : ℝ → ℕ}
    (hT : Tendsto (fun k : ℕ => chebyshevLogRatio k / (k : ℝ)) atTop (nhds C))
    (hn : Tendsto n atTop atTop)
    (hscale : Tendsto (fun x => (n x : ℝ) / x) atTop (nhds (1 / 30))) :
    Tendsto (fun x => chebyshevLogRatio (n x) / x) atTop (nhds (C / 30)) := by
  rw [div_eq_mul_one_div C 30]
  refine ((hT.comp hn).mul hscale).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with x hx
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hx.ne')

/-- Every slope below `C/30` is an eventual lower bound for `ψ` on the real line. -/
theorem eventually_mul_le_psi {C L : ℝ}
    (hT : Tendsto (fun n : ℕ => chebyshevLogRatio n / (n : ℝ)) atTop (nhds C))
    (hL : L < C / 30) : ∀ᶠ x : ℝ in atTop, L * x ≤ ψ x := by
  let n (x : ℝ) := ⌊(1 / 30 : ℝ) * x⌋₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 30))
  have hlim := tendsto_chebyshevLogRatio_rounded hT hn
    (tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1 / 30))
  filter_upwards [hlim.eventually_const_lt hL, eventually_gt_atTop 0] with x hlow hx
  have hfloor : 30 * (n x : ℝ) ≤ x := by
    have h := Nat.floor_le (show 0 ≤ (1 / 30 : ℝ) * x by positivity)
    dsimp [n]
    linarith only [h]
  exact ((lt_div_iff₀ hx).mp hlow).le.trans
    ((chebyshevLogRatio_le_psi (n x)).trans (psi_mono hfloor))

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

/-- Every slope above `C/25` is an eventual upper bound for `ψ` on the real line. -/
theorem eventually_psi_le_mul {C U : ℝ}
    (hT : Tendsto (fun n : ℕ => chebyshevLogRatio n / (n : ℝ)) atTop (nhds C))
    (hU : C / 25 < U) : ∀ᶠ x : ℝ in atTop, ψ x ≤ U * x := by
  let f (x : ℝ) := ψ x / x
  let S := limsup f atTop
  let n (x : ℝ) := ⌈(1 / 30 : ℝ) * x⌉₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 30))
  have hscale : Tendsto (fun x => (n x : ℝ) / x) atTop (nhds (1 / 30)) :=
    tendsto_nat_ceil_mul_div_atTop (by norm_num)
  have hfive : Tendsto (fun x => 5 * (n x : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by norm_num)
  have step (V : ℝ) (hV : S < V) : S ≤ C / 30 + V / 6 := by
    have hlim := (tendsto_chebyshevLogRatio_rounded hT hn hscale).add
      (hscale.const_mul (5 * V))
    have hle : f ≤ᶠ[atTop] (fun x => chebyshevLogRatio (n x) / x + 5 * V * ((n x : ℝ) / x)) := by
      filter_upwards [hfive.eventually (eventually_psi_le_mul_of_limsup_lt hV),
        eventually_gt_atTop (0 : ℝ)] with x hsmall hx
      have harg : x ≤ 30 * (n x : ℝ) := by
        have h := Nat.le_ceil ((1 / 30 : ℝ) * x)
        dsimp [n]
        linarith only [h]
      have hrec := psi_sub_le_chebyshevLogRatio (n x)
      dsimp [f]
      rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hx]
      linarith only [psi_mono harg, hrec, hsmall]
    calc S ≤ _ := limsup_le_limsup hle isCoboundedUnder_psi_div hlim.isBoundedUnder_le
      _ = C / 30 + 5 * V * (1 / 30) := hlim.limsup_eq
      _ = _ := by ring
  have hS : S ≤ C / 25 := by
    have : 6 * (S - C / 30) ≤ S := by
      apply le_of_forall_gt_imp_ge_of_dense
      intro V hV
      linarith only [step V hV]
    linarith only [this]
  exact eventually_psi_le_mul_of_limsup_lt (hS.trans_lt hU)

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
  have hratio := tendsto_chebyshevLogRatio_rounded hT hseven hsevenScale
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

end ErdosSwarm.Erdos30
