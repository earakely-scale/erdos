import ErdosSwarm.Erdos30LinearWeights
import ErdosSwarm.Erdos30Turan
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A ramp upper bound for Erdős #30

Use the ramp from `experiments/erdos30/b3_slack/NOTES.md` with the two
linear weights. This avoids estimating the tail of the renewal table.
The width parameter T is rounded up from √2 N^(3/4). Keeping the
finite factors gives a remainder of one for every N. The error
exponent in the open problem remains out of reach here.
-/

namespace ErdosSwarm.Erdos30

open Finset Filter

/-- A probability ramp with explicit mean and a bound on the squared norm. -/
theorem exists_ramp_kernel (T : ℕ) :
    ∃ p : ℕ → ℝ, (∀ i ≤ T, 0 ≤ p i) ∧
      (∑ i ∈ range (T+1), p i) = 1 ∧
      (∑ i ∈ range (T+1), (i : ℝ) * p i) = T/3 ∧
      (∑ i ∈ range (T+1), p i ^ 2) ≤ 4/(3*(T+1)) := by
  have hi : ∑ i ∈ range (T+1), (i : ℝ) = T*(T+1)/2 := by
    induction T with
    | zero => norm_num
    | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
  have hs : ∑ i ∈ range (T+1), (i : ℝ)^2 = T*(T+1)*(2*T+1)/6 := by
    clear hi
    induction T with
    | zero => norm_num
    | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
  let c := 2/(((T : ℝ)+1)*(T+2))
  refine ⟨fun i => ((T : ℝ)+1-i)*c, fun i h => mul_nonneg ?_ (by unfold c; positivity),
    ?_, ?_, ?_⟩
  · linarith [show (i : ℝ) ≤ T by exact_mod_cast h]
  · rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, hi]
    unfold c
    push_cast
    field_simp
    ring
  · simp only [← mul_assoc, ← sum_mul, mul_sub, ← pow_two]
    rw [sum_sub_distrib, ← sum_mul, hi, hs]
    unfold c
    field_simp
    ring
  · simp only [mul_pow, ← sum_mul, sub_sq]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum, hi, hs]
    unfold c
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) T]

/-- Write N = 4x⁴ and T = 4x³+d. After clearing denominators the terms
of degree higher than twelve cancel. Group the remaining terms in powers
of x with coefficients nonnegative on 0 ≤ d ≤ 1. -/
private theorem ramp_comparison (x d : ℝ) (hx : 1/2 ≤ x) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    let T := 4*x^3+d
    let J := 4*x^4+T
    let D := J+T/3
    let B := 2*x^2+4*x/3+1
    J^2 * (D * (3*(T+1)) + B * (J+T) * 4) ≤ B^2 * D^2 * (3*(T+1)) := by
  intro T J D B
  have hx0 : 0 ≤ x := by linarith
  have hd2 : d^2 ≤ 1 := pow_le_one₀ hd hd'
  have hi : 0 ≤ 2304*x^2-2624*x+1536 := by nlinarith [sq_nonneg (48*x-28)]
  have hj : 0 ≤ 9600-6048*d-2736*d^2 := by linarith
  have hk : 0 ≤ 3936-756*d-612*d^2 := by linarith
  have hl : 0 ≤ x*(3936-756*d-612*d^2) + 1152-1392*d-960*d^2 := by
    linarith [mul_le_mul_of_nonneg_right hx hk]
  have hm : 0 ≤ 384*x+144-180*d-108*d^2 := by linarith
  have he : 27 * (B^2 * D^2 * (3*(T+1)) - J^2 * (D * (3*(T+1)) + B * (J+T) * 4)) =
      x^10 * (2304*x^2-2624*x+1536) + 1152*d*x^10 + (24192+8832*d)*x^9 +
      (23824+8112*d-864*d^2)*x^8 + (9600-6048*d-2736*d^2)*x^7 +
      (2304+2496*d-480*d^2)*x^6 + (8960*d+4224*d^2)*x^5 +
      (x*(3936-756*d-612*d^2) + 1152-1392*d-960*d^2)*d*x^3 +
      (832+400*d)*d^2*x^2 + 96*d^3*x + (384*x+144-180*d-108*d^2)*d^2 := by
    unfold B D J T
    ring
  have h8 : 0 ≤ 23824+8112*d-864*d^2 := by linarith
  have h6 : 0 ≤ 2304+2496*d-480*d^2 := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0 : ℝ) < 27)
  rw [he]
  positivity

private theorem compare_quadratic {k B U V W : ℝ} (hb : 0 < B) (hu : 0 < U)
    (hv : 0 ≤ V) (hk : k^2 * U ≤ V + k * W) (hc : V + B * W ≤ B^2 * U) :
    k ≤ B := by
  by_contra! h
  have hk' := mul_le_mul_of_nonneg_right hk hb.le
  have hc' := mul_le_mul_of_nonneg_right hc (hb.trans h).le
  linarith only [hk',hc',mul_nonneg (sub_nonneg.mpr h.le) hv,
    mul_pos (sub_pos.mpr h) (mul_pos (hb.trans h) (mul_pos hb hu))]

/-- A uniform upper bound with the ramp coefficient and an additive one. -/
theorem h_le_sqrt_add_ramp (N : ℕ) :
    (_root_.Erdos30.h N : ℝ) ≤ Real.sqrt N +
      (2 * Real.sqrt 2 / 3) * (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  by_cases h0 : N = 0
  · subst N
    rw [h_zero]
    push_cast
    positivity
  let q := (N : ℝ) ^ (4⁻¹ : ℝ)
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hq : 1 ≤ q := Real.one_le_rpow hN (by norm_num)
  have hq4 : q^4 = N := by
    unfold q
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  let x := Real.sqrt 2 * q / 2
  have hr := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hx : 1/2 ≤ x := by
    have hr' : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    unfold x
    nlinarith
  have hx2 : 2*x^2 = q^2 := by unfold x; rw [div_pow, mul_pow, hr]; ring
  have hx4 : 4*x^4 = N := by rw [← hq4, show q^4 = (q^2)^2 by ring, ← hx2]; ring
  have hsqrt : Real.sqrt N = 2*x^2 := by
    rw [← hq4, show q^4 = (q^2)^2 by ring, Real.sqrt_sq (sq_nonneg _), hx2]
  let T := ⌈4*x^3⌉₊
  let J := (N : ℝ) + T
  let D := J + T/3
  let B := 2*x^2+4*x/3+1
  let k : ℝ := _root_.Erdos30.h N
  have hx0 : 0 < x := by linarith
  have hB : 0 < B := by unfold B; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hD : 0 < D := by unfold D; positivity
  have ht : 0 < 3*((T : ℝ)+1) := by positivity
  obtain ⟨p,hp,hm,hmean,hsq⟩ := exists_ramp_kernel T
  obtain ⟨A,hA,hS,hk⟩ := exists_eq_h N
  have h := linear_weight_bound hA hS p hp hm
  dsimp only at h
  rw [hk,hmean,show (N : ℝ) + T + T - 2*(T/3) = D by unfold D J; ring] at h
  have hmain : k^2 * D^2 ≤ J^2 * (D + k*(J+T) * (4/(3*(T+1)))) := by
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hsq ?_)) (sq_nonneg J))
    positivity
  have hlo : 4*x^3 ≤ T := Nat.le_ceil _
  have hhi : (T : ℝ) < 4*x^3+1 := Nat.ceil_lt_add_one (by positivity)
  have hc := ramp_comparison x (T-4*x^3) hx (by linarith) (by linarith)
  dsimp only at hc
  rw [add_sub_cancel, hx4] at hc
  rw [hsqrt,show 2 * Real.sqrt 2 / 3 * (N : ℝ) ^ (4⁻¹ : ℝ) = 4*x/3 by unfold x q; ring]
  refine compare_quadratic (k := k) (B := B) (U := D^2 * (3*(T+1)))
    (V := J^2 * (D * (3*(T+1)))) (W := J^2 * ((J+T)*4))
    hB (by positivity) (by positivity) ?_ ?_
  · have hscaled := mul_le_mul_of_nonneg_right hmain ht.le
    rw [mul_assoc (J^2), add_mul, mul_assoc (k*(J+T)), div_mul_cancel₀ _ ht.ne'] at hscaled
    linarith only [hscaled]
  · change J^2 * (D * (3*(T+1)) + B * (J+T) * 4) ≤ B^2 * D^2 * (3*(T+1)) at hc
    linarith only [hc]

/-- Any strictly larger coefficient absorbs the constant term eventually. -/
theorem eventually_h_le_sqrt_add_of_ramp {c : ℝ} (hc : 2 * Real.sqrt 2 / 3 < c) :
    ∀ᶠ N : ℕ in atTop, (_root_.Erdos30.h N : ℝ) ≤
      Real.sqrt N + c * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (4⁻¹ : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (4⁻¹ : ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (1 / (c - 2 * Real.sqrt 2 / 3))] with N hN
  have hrem := (div_le_iff₀ (sub_pos.mpr hc)).mp hN
  linarith only [hN, hrem, h_le_sqrt_add_ramp N]

end ErdosSwarm.Erdos30
