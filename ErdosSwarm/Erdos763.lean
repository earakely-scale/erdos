import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib

/-!
# Erdős Problem 763: the Erdős–Fuchs theorem

For `A ⊆ ℕ` let `r n = sumRep A n`. If `c > 0` then `∑ n ≤ N, r n` is not
`c N + o(N ^ (1/4) / √(log N))` (`erdos_fuchs`), so it is not `c N + O(1)` (`erdos_763`).

The proof is Newman's. Let `f z = ∑ a ∈ A, z ^ a` and let `E` be the power series of the error
term. Then `f² = (1 - z) E + c z / (1 - z)`. Multiply by `q²` with `q = 1 + z + ⋯ + z ^ (m - 1)` and
integrate the absolute value over the circle of radius `1 - d` (`integral_ineq`).

* The coefficients of `f q` are natural numbers, so by Parseval's identity the left side is at least
  `f (x) q (x)` at `x = (1 - d) ^ 2`, of order `m / √d`.
* The term with `c` is `O(m² log (1 / d))`, and `|(1 - z) q| ≤ 2` bounds the term with `E` by the
  mean squares of `q` and `E`.

With `d = 1 / s²` and `m` a small multiple of `s / log s` this is a contradiction for large `s`.
The error `o(N ^ (1/4))` of Montgomery and Vaughan (`variants.montgomery_vaughan`) is not proved
here.
-/

namespace ErdosSwarm.Erdos763

open Finset Filter MeasureTheory Real AdditiveCombinatorics Asymptotics

/-- The power series with coefficients `u`. -/
noncomputable def G (u : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n, (u n : ℂ) * z ^ n

/-- The point of the circle of radius `r` at angle `t`. -/
noncomputable def pt (r t : ℝ) : ℂ := r * Complex.exp (t * Complex.I)

theorem norm_pt {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖pt r t‖ = r := by
  rw [pt, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg hr]

theorem continuous_pt (r : ℝ) : Continuous (pt r) := by unfold pt; fun_prop

theorem norm_term {r : ℝ} (hr : 0 ≤ r) (u : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ‖(u n : ℂ) * pt r t ^ n‖ = |u n| * r ^ n := by
  rw [norm_mul, norm_pow, norm_pt hr, Complex.norm_real, Real.norm_eq_abs]

theorem continuous_G {r : ℝ} (hr : 0 ≤ r) {u : ℕ → ℝ} (hu : Summable fun n => |u n| * r ^ n) :
    Continuous fun t => G u (pt r t) := by
  refine continuous_tsum (fun n => ?_) hu fun n t => (norm_term hr u n t).le
  have := continuous_pt r
  fun_prop

theorem integral_pt_mul_conj {r : ℝ} (m n : ℕ) :
    ∫ t in (-π)..π, pt r t ^ n * (starRingEnd ℂ) (pt r t ^ m) =
      if m = n then 2 * π * (r : ℂ) ^ (2 * n) else 0 := by
  have h : ∀ t : ℝ, pt r t ^ n * (starRingEnd ℂ) (pt r t ^ m) =
      (r : ℂ) ^ (n + m) * Complex.exp ((((n : ℂ) - m) * Complex.I) * t) := by
    intro t
    simp only [pt, map_pow, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I, map_natCast, mul_pow, ← Complex.exp_nat_mul]
    rw [mul_mul_mul_comm, ← pow_add, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hmn
  · subst hmn
    simp
    ring
  · have hc : ((n : ℂ) - m) * Complex.I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 fun h => hmn (by exact_mod_cast h.symm)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((n - m) * Complex.I * (π : ℝ)) =
        Complex.exp ((n - m) * Complex.I * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨(n : ℤ) - m, by push_cast; ring⟩
    rw [this, sub_self, zero_div, mul_zero]

/-- Parseval's identity on the circle of radius `r`. -/
theorem parseval {r : ℝ} (hr : 0 ≤ r) {u : ℕ → ℝ} (hu : Summable fun n => |u n| * r ^ n) :
    HasSum (fun n => 2 * π * (u n ^ 2 * r ^ (2 * n))) (∫ t in (-π)..π, ‖G u (pt r t)‖ ^ 2) := by
  have hsum : ∀ t, HasSum (fun n => (u n : ℂ) * pt r t ^ n) (G u (pt r t)) := fun t =>
    (Summable.of_norm (by simpa only [norm_term hr] using hu)).hasSum
  have hG := continuous_G hr hu
  have hp := continuous_pt r
  have hconj := Complex.continuous_conj
  have hbd : ∀ t, ‖G u (pt r t)‖ ≤ ∑' n, |u n| * r ^ n := fun t =>
    tsum_of_norm_bounded hu.hasSum fun n => (norm_term hr u n t).le
  set K := ∑' n, |u n| * r ^ n
  -- the coefficients of `G`
  have h1 : ∀ n, ∫ t in (-π)..π, pt r t ^ n * (starRingEnd ℂ) (G u (pt r t)) =
      2 * π * ((u n : ℂ) * (r : ℂ) ^ (2 * n)) := by
    intro n
    have := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := -π) (b := π)
      (F := fun m t => pt r t ^ n * (starRingEnd ℂ) ((u m : ℂ) * pt r t ^ m))
      (f := fun t => pt r t ^ n * (starRingEnd ℂ) (G u (pt r t)))
      (fun m _ => r ^ n * (|u m| * r ^ m))
      (fun m => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun m => .of_forall fun t _ => by
        rw [norm_mul, RCLike.norm_conj, norm_term hr, norm_pow, norm_pt hr])
      (.of_forall fun t _ => hu.mul_left _)
      (by simp)
      (.of_forall fun t _ => ((Complex.hasSum_conj'.2 (hsum t)).mul_left _))
    refine this.unique ?_
    have h2 : ∀ m, ∫ t in (-π)..π, pt r t ^ n * (starRingEnd ℂ) ((u m : ℂ) * pt r t ^ m) =
        if m = n then 2 * π * ((u n : ℂ) * (r : ℂ) ^ (2 * n)) else 0 := by
      intro m
      have : ∀ t, pt r t ^ n * (starRingEnd ℂ) ((u m : ℂ) * pt r t ^ m) =
          (u m : ℂ) * (pt r t ^ n * (starRingEnd ℂ) (pt r t ^ m)) := fun t => by
        rw [map_mul, Complex.conj_ofReal]; ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, integral_pt_mul_conj]
      split_ifs with h
      · subst h; ring
      · simp
    simp_rw [h2]
    exact hasSum_ite_eq n _
  have h3 := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := -π) (b := π)
      (F := fun n t => ((u n : ℂ) * pt r t ^ n) * (starRingEnd ℂ) (G u (pt r t)))
      (f := fun t => G u (pt r t) * (starRingEnd ℂ) (G u (pt r t)))
      (fun n _ => (|u n| * r ^ n) * K)
      (fun m => (by fun_prop : Continuous _).aestronglyMeasurable)
      (fun m => .of_forall fun t _ => by
        rw [norm_mul, RCLike.norm_conj, norm_term hr]
        exact mul_le_mul_of_nonneg_left (hbd t) (by positivity))
      (.of_forall fun t _ => hu.mul_right _)
      (by simp)
      (.of_forall fun t _ => (hsum t).mul_right _)
  have h4 : ∀ t, G u (pt r t) * (starRingEnd ℂ) (G u (pt r t)) =
      ((‖G u (pt r t)‖ ^ 2 : ℝ) : ℂ) := fun t => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h4, intervalIntegral.integral_ofReal, mul_assoc (u _ : ℂ),
    intervalIntegral.integral_const_mul, h1] at h3
  rw [← Complex.hasSum_ofReal]
  have h5 : (fun n => ((2 * π * (u n ^ 2 * r ^ (2 * n)) : ℝ) : ℂ)) =
      fun n => (u n : ℂ) * (2 * π * ((u n : ℂ) * (r : ℂ) ^ (2 * n))) := by
    funext n; push_cast; ring
  rw [h5]
  exact h3

/-- A lower bound for the distance from `1` to the circle of radius `1 - d`. -/
theorem le_norm_one_sub_pt {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) (ht : |t| ≤ π) :
    d + |t| ≤ 4 * ‖1 - pt (1 - d) t‖ := by
  have h1 : ‖1 - pt (1 - d) t‖ ^ 2 = d ^ 2 + 2 * (1 - d) * (1 - cos t) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [pt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have h2 := Real.cos_le_one_sub_mul_cos_sq ht
  have h3 : (1 : ℝ) / 5 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h4 : t ^ 2 / 5 ≤ 1 - cos t := by nlinarith [sq_nonneg t]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, h1]
  have h5 : (1 - cos t) * (3 / 2) ≤ 2 * (1 - d) * (1 - cos t) := by nlinarith [cos_le_one t]
  nlinarith [sq_abs t, sq_nonneg (d - |t|)]

/-- The mean of `1 / |1 - z|` on the circle of radius `1 - d` is `O(log (1 / d))`. -/
theorem integral_inv_norm_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) :
    ∫ t in (-π)..π, ‖1 - pt (1 - d) t‖⁻¹ ≤ 32 * log (1 / d) := by
  have hp := continuous_pt (1 - d)
  have hpos : ∀ t, 0 < ‖1 - pt (1 - d) t‖ := fun t => by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have := norm_pt (by linarith : (0 : ℝ) ≤ 1 - d) t
    rw [← h, norm_one] at this
    linarith
  have hc : Continuous fun t => ‖1 - pt (1 - d) t‖⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => (hpos t).ne'
  have hc' : Continuous fun t : ℝ => 4 * (d + |t|)⁻¹ :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => by positivity)
  have h0 : ∫ t in (0 : ℝ)..π, 4 * (d + |t|)⁻¹ = 4 * log ((d + π) / d) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [← integral_inv_of_pos hd (by positivity : 0 < d + π)]
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := π) (fun x : ℝ => x⁻¹) d
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le pi_pos.le] at ht
    simp only [abs_of_nonneg ht.1]
  have h0' : ∫ t in (-π)..0, 4 * (d + |t|)⁻¹ = 4 * log ((d + π) / d) := by
    rw [← h0]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun t : ℝ => 4 * (d + |t|)⁻¹)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  calc ∫ t in (-π)..π, ‖1 - pt (1 - d) t‖⁻¹
      ≤ ∫ t in (-π)..π, 4 * (d + |t|)⁻¹ := by
        refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
          (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _) fun t ht => ?_
        have := le_norm_one_sub_pt hd hd' (abs_le.2 ht)
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (hpos t) (by positivity)]
        linarith
    _ = 8 * log ((d + π) / d) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
          (hc'.intervalIntegrable _ _) (hc'.intervalIntegrable _ _), h0, h0']
        ring
    _ ≤ 8 * log ((1 / d) ^ 4) := by
        have : (d + π) / d ≤ (1 / d) ^ 4 := by
          rw [one_div, inv_pow, div_eq_mul_inv, ← one_div (d ^ 4), ← div_eq_mul_inv,
            div_le_div_iff₀ hd (by positivity)]
          have h1 : d ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hd.le hd' 3
          have h2 : (d + π) * d ^ 3 ≤ 1 := by
            nlinarith [pi_lt_d2, pi_pos, pow_pos hd 3]
          nlinarith
        gcongr
    _ = 32 * log (1 / d) := by rw [log_pow]; push_cast; ring

/-- Polynomial growth, enough for all sums below to converge. -/
def Gr (u : ℕ → ℝ) : Prop := ∃ C, ∀ n, |u n| ≤ C * ((n : ℝ) + 1) ^ 2

theorem Gr.summable {u : ℕ → ℝ} (hu : Gr u) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n => |u n| * r ^ n := by
  obtain ⟨C, hC⟩ := hu
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hn
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hr n))
    ((((h2.add (h1.mul_left 2)).add h0).mul_left C).congr fun n => ?_)
  simp only [pow_zero, pow_one]
  ring

theorem Gr.summable_norm {u : ℕ → ℝ} (hu : Gr u) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => ‖(u n : ℂ) * z ^ n‖ := by
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using
    hu.summable (norm_nonneg z) hz

theorem G_mul {u v : ℕ → ℝ} (hu : Gr u) (hv : Gr v) {z : ℂ} (hz : ‖z‖ < 1) :
    G u z * G v z = G (fun n => ∑ p ∈ antidiagonal n, u p.1 * v p.2) z := by
  rw [G, G, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hu.summable_norm hz) (hv.summable_norm hz), G]
  refine tsum_congr fun n => ?_
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, pow_add]
  ring

theorem G_ofReal (u : ℕ → ℝ) (x : ℝ) : G u (x : ℂ) = ((∑' n, u n * x ^ n : ℝ) : ℂ) := by
  rw [G, Complex.ofReal_tsum]
  push_cast
  rfl

theorem gr_of_le {u : ℕ → ℝ} (h : ∀ n, |u n| ≤ ((n : ℝ) + 1) ^ 2) : Gr u := ⟨1, by simpa using h⟩

theorem gr_one : Gr fun _ => 1 := gr_of_le fun n => by
  rw [abs_one]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The coefficients of `1 + z + ... + z ^ (m - 1)`. -/
noncomputable def block (m n : ℕ) : ℝ := if n < m then 1 else 0

theorem gr_block (m : ℕ) : Gr (block m) := gr_of_le fun n => by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold block
  split_ifs
  · rw [abs_one]; nlinarith
  · rw [abs_zero]; positivity

theorem G_block (m : ℕ) (z : ℂ) : G (block m) z = ∑ n ∈ range m, z ^ n := by
  rw [G, tsum_eq_sum (s := range m) fun n hn => by simp [block, mem_range.not.1 hn]]
  exact sum_congr rfl fun n hn => by simp [block, mem_range.1 hn]

theorem G_one {z : ℂ} (hz : ‖z‖ < 1) : G (fun _ => 1) z = (1 - z)⁻¹ := by
  simp [G, tsum_geometric_of_norm_lt_one hz]

/-- The indicator function of `A`. -/
noncomputable def ind (A : Set ℕ) : ℕ → ℝ := by classical exact fun n => if n ∈ A then 1 else 0

theorem gr_ind (A : Set ℕ) : Gr (ind A) := gr_of_le fun n => by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold ind
  split_ifs
  · rw [abs_one]; nlinarith
  · rw [abs_zero]; positivity

theorem gr_nat (c : ℝ) : Gr fun n => c * n := ⟨|c|, fun n => by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_mul, abs_of_nonneg this]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c)⟩

theorem Gr.sub {u v : ℕ → ℝ} (hu : Gr u) (hv : Gr v) : Gr fun n => u n - v n := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hv
  exact ⟨C + D, fun n => by linarith [abs_sub (u n) (v n), hC n, hD n]⟩

/-- `f² = (1 - z) E + c z / (1 - z)`. -/
theorem sq_identity (R S : ℕ → ℝ) (c : ℝ) {a : ℕ → ℝ} (ha : Gr a)
    (hR : ∀ n, R n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) (hRg : Gr R)
    (hS : ∀ n, S n = ∑ k ∈ range (n + 1), R k) (hSg : Gr S) {z : ℂ} (hz : ‖z‖ < 1) :
    G S z = G a z ^ 2 * (1 - z)⁻¹ ∧
    G a z ^ 2 = (1 - z) * G (fun n => S n - c * n) z + c * z * (1 - z)⁻¹ := by
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl; simp at hz
  have h1 : G S z = G a z ^ 2 * (1 - z)⁻¹ := by
    rw [pow_two, G_mul ha ha hz, ← G_one hz, ← (funext hR : R = _), G_mul hRg gr_one hz]
    congr 1
    funext n
    rw [hS, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  refine ⟨h1, ?_⟩
  have h2 : G (fun n => S n - c * n) z = G S z - c * (z / (1 - z) ^ 2) := by
    rw [← tsum_coe_mul_geometric_of_norm_lt_one hz, ← tsum_mul_left, G, G,
      ← (hSg.summable_norm hz).of_norm.tsum_sub (((gr_nat c).summable_norm hz).of_norm.congr
        fun n => by push_cast; ring)]
    exact tsum_congr fun n => by push_cast; ring
  rw [h2, h1]
  field_simp
  ring

/-- The integral inequality. -/
theorem integral_ineq {a R S : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : Gr a)
    (hR : ∀ n, R n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) (hRg : Gr R)
    (hS : ∀ n, S n = ∑ k ∈ range (n + 1), R k) (hSg : Gr S) (m : ℕ) {d l : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 4) (hl : 0 < l) :
    ∑' n, (∑ p ∈ antidiagonal n, a p.1 * block m p.2) ^ 2 * (1 - d) ^ (2 * n) ≤
      6 * c * m ^ 2 * log (1 / d) + l * m +
        l⁻¹ * ∑' n, (S n - c * n) ^ 2 * (1 - d) ^ (2 * n) := by
  have hr : (0 : ℝ) ≤ 1 - d := by linarith
  have hr1 : 1 - d < 1 := by linarith
  have hEg := hSg.sub (gr_nat c)
  set E := fun n : ℕ => S n - c * n
  set h := fun n : ℕ => ∑ p ∈ antidiagonal n, a p.1 * block m p.2
  have hnorm : ∀ t, ‖pt (1 - d) t‖ < 1 := fun t => by rwa [norm_pt hr]
  have hp := continuous_pt (1 - d)
  have hGa := continuous_G hr (ha.summable hr hr1)
  have hGq := continuous_G hr ((gr_block m).summable hr hr1)
  have hGE := continuous_G hr (hEg.summable hr hr1)
  have hz1 : ∀ t, (1 : ℂ) - pt (1 - d) t ≠ 0 := fun t h0 => by
    have := hnorm t
    rw [← sub_eq_zero.1 h0, norm_one] at this
    exact this.false
  have hci : Continuous fun t => ‖1 - pt (1 - d) t‖⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t => (norm_ne_zero_iff.2 (hz1 t))
  -- pointwise bound on the circle
  have hpt : ∀ t, ‖G h (pt (1 - d) t)‖ ^ 2 ≤ c * m ^ 2 * ‖1 - pt (1 - d) t‖⁻¹ +
      (l * ‖G (block m) (pt (1 - d) t)‖ ^ 2 + l⁻¹ * ‖G E (pt (1 - d) t)‖ ^ 2) := by
    intro t
    set z := pt (1 - d) t
    have hz : ‖z‖ < 1 := hnorm t
    have hq : ‖G (block m) z‖ ≤ m := by
      rw [G_block]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun n _ => ?_).trans (by simp))
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz.le
    have hq2 : ‖(1 - z) * G (block m) z‖ ≤ 2 := by
      rw [G_block, mul_comm, geom_sum_mul_neg]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      linarith [pow_le_one₀ (n := m) (norm_nonneg z) hz.le]
    have h1 : G h z ^ 2 = ((1 - z) * G (block m) z) * (G (block m) z * G E z) +
        c * z * (1 - z)⁻¹ * G (block m) z ^ 2 := by
      rw [← G_mul ha (gr_block m) hz, mul_pow, (sq_identity R S c ha hR hRg hS hSg hz).2]
      ring
    have h2 : ‖((1 - z) * G (block m) z) * (G (block m) z * G E z)‖ ≤
        l * ‖G (block m) z‖ ^ 2 + l⁻¹ * ‖G E z‖ ^ 2 := by
      rw [norm_mul, norm_mul (G (block m) z)]
      refine (mul_le_mul_of_nonneg_right hq2 (by positivity)).trans ?_
      have h3 := mul_nonneg (inv_pos.2 hl).le (sq_nonneg (l * ‖G (block m) z‖ - ‖G E z‖))
      have h4 : l⁻¹ * (l * ‖G (block m) z‖ - ‖G E z‖) ^ 2 = l * ‖G (block m) z‖ ^ 2 -
          2 * (‖G (block m) z‖ * ‖G E z‖) + l⁻¹ * ‖G E z‖ ^ 2 := by field_simp; ring
      linarith
    have h3 : ‖c * z * (1 - z)⁻¹ * G (block m) z ^ 2‖ ≤ c * m ^ 2 * ‖1 - z‖⁻¹ := by
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
      calc c * ‖z‖ * ‖1 - z‖⁻¹ * ‖G (block m) z‖ ^ 2 ≤ c * 1 * ‖1 - z‖⁻¹ * (m : ℝ) ^ 2 := by
            gcongr
        _ = _ := by ring
    rw [← norm_pow, h1]
    linarith [norm_add_le (((1 - z) * G (block m) z) * (G (block m) z * G E z))
      (c * z * (1 - z)⁻¹ * G (block m) z ^ 2)]
  have hhS : ∀ t, G h (pt (1 - d) t) = G a (pt (1 - d) t) * G (block m) (pt (1 - d) t) :=
    fun t => (G_mul ha (gr_block m) (hnorm t)).symm
  have hGh : Continuous fun t => G h (pt (1 - d) t) := by
    simp_rw [hhS]; exact hGa.mul hGq
  have hhs : Summable fun n => |h n| * (1 - d) ^ n := by
    have := (summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n => a n * (1 - d) ^ n) (g := fun n => block m n * (1 - d) ^ n)
      (by simpa [abs_mul, abs_of_nonneg hr] using ha.summable hr hr1)
      (by simpa [abs_mul, abs_of_nonneg hr] using (gr_block m).summable hr hr1))
    refine this.congr fun n => ?_
    rw [← abs_of_nonneg (pow_nonneg hr n), ← abs_mul, ← Real.norm_eq_abs, sum_mul]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, pow_add]
    ring
  have P1 := (parseval hr hhs).tsum_eq
  have P2 := (parseval hr ((gr_block m).summable hr hr1)).tsum_eq
  have P3 := (parseval hr (hEg.summable hr hr1)).tsum_eq
  rw [tsum_mul_left] at P1 P2 P3
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume (-π) π :=
    fun hf => hf.intervalIntegrable _ _
  have c1 : Continuous fun t => c * m ^ 2 * ‖1 - pt (1 - d) t‖⁻¹ := by fun_prop
  have c2 : Continuous fun t => l * ‖G (block m) (pt (1 - d) t)‖ ^ 2 := by fun_prop
  have c3 : Continuous fun t => l⁻¹ * ‖G E (pt (1 - d) t)‖ ^ 2 := by fun_prop
  have cg : Continuous fun t => ‖G h (pt (1 - d) t)‖ ^ 2 := hGh.norm.pow 2
  have c4 : Continuous fun t => l * ‖G (block m) (pt (1 - d) t)‖ ^ 2 +
      l⁻¹ * ‖G E (pt (1 - d) t)‖ ^ 2 := c2.add c3
  have c5 : Continuous fun t => c * m ^ 2 * ‖1 - pt (1 - d) t‖⁻¹ +
      (l * ‖G (block m) (pt (1 - d) t)‖ ^ 2 + l⁻¹ * ‖G E (pt (1 - d) t)‖ ^ 2) := c1.add c4
  have I := intervalIntegral.integral_mono_on (by linarith [pi_pos] : -π ≤ π)
    (ii cg) (ii c5) fun t _ => hpt t
  rw [intervalIntegral.integral_add (ii c1) (ii c4),
    intervalIntegral.integral_add (ii c2) (ii c3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← P1, ← P2, ← P3] at I
  have hq : ∑' n, block m n ^ 2 * (1 - d) ^ (2 * n) ≤ (m : ℝ) := by
    rw [tsum_eq_sum (s := range m) fun n hn => by simp [block, mem_range.not.1 hn]]
    refine (sum_le_card_nsmul _ _ 1 fun n hn => ?_).trans (by simp)
    simp only [block, mem_range.1 hn, if_true, one_pow, one_mul]
    exact pow_le_one₀ hr hr1.le
  have hlog : 0 ≤ log (1 / d) := log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have h5 := mul_le_mul_of_nonneg_left (integral_inv_norm_le hd hd')
    (by positivity : 0 ≤ c * (m : ℝ) ^ 2)
  have h6 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * π * l)
  have h7 : 32 * (c * (m : ℝ) ^ 2 * log (1 / d)) ≤
      2 * π * (6 * (c * m ^ 2 * log (1 / d))) := by
    have : 0 ≤ c * (m : ℝ) ^ 2 * log (1 / d) := by positivity
    nlinarith [pi_gt_d2]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * π)
  linarith

/-- `√n / log n` against a linear function whose sum over the circle weights is `O(s³ / log s)`. -/
theorem sqrt_div_log_le {s : ℝ} (hs : 2 ≤ s) {n : ℕ} (hn : 3 ≤ n) :
    √n / log n ≤ 2 / log s * (s + n / s) := by
  have hs0 : 0 < s := by linarith
  have hls : 0 < log s := log_pos (by linarith)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : 1 ≤ log n := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  have hsq : √(n : ℝ) ^ 2 = n := sq_sqrt (by linarith)
  have h1 : 2 * √(n : ℝ) ≤ s + n / s := by
    rw [← sub_nonneg]
    have : s + n / s - 2 * √(n : ℝ) = (√(n : ℝ) - s) ^ 2 / s := by
      rw [eq_div_iff hs0.ne']; field_simp; rw [sub_sq, hsq]; ring
    rw [this]; positivity
  have h0 : 0 ≤ (n : ℝ) / s := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hls]
  rcases le_total s n with h | h
  · have h2 : log s ≤ log n := log_le_log hs0 h
    have h3 := sqrt_nonneg (n : ℝ)
    nlinarith
  · have h2 : √(n : ℝ) ≤ √s := sqrt_le_sqrt h
    have h3 : log s ≤ 2 * √s := by
      have h4 := log_le_sub_one_of_pos (sqrt_pos.2 hs0)
      have h5 : log s = 2 * log √s := by rw [log_sqrt hs0.le]; ring
      linarith
    have h6 : √(n : ℝ) * log s ≤ √s * (2 * √s) := by gcongr
    have h7 := mul_self_sqrt hs0.le
    nlinarith

/-- The error term in mean square. -/
theorem tsum_sq_le {e : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {n₀ : ℕ} (h3 : 3 ≤ n₀)
    (he : ∀ n ≥ n₀, e n ^ 2 ≤ δ * (√n / log n)) {s : ℝ} (hs : 2 ≤ s) :
    ∑' n, e n ^ 2 * (1 - 1 / s ^ 2) ^ (2 * n) ≤
      ∑ n ∈ range n₀, e n ^ 2 + 4 * δ * s ^ 3 / log s := by
  have hs0 : 0 < s := by linarith
  have hls : 0 < log s := log_pos (by linarith)
  have hd : 0 < 1 / s ^ 2 := by positivity
  have hd1 : 1 / s ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  set r := 1 - 1 / s ^ 2 with hr
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have H0 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left s
  have H1 := (hasSum_coe_mul_geometric_of_norm_lt_one hrn).mul_left (1 / s)
  have H2 := (H0.add H1).mul_left (δ * (2 / log s))
  have H3 : HasSum (fun n => if n < n₀ then e n ^ 2 else 0)
      (∑ n ∈ range n₀, if n < n₀ then e n ^ 2 else 0) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by simp [mem_range.not.1 hn]
  have H4 := H3.add H2
  have hle : ∀ n, e n ^ 2 * r ^ (2 * n) ≤ (if n < n₀ then e n ^ 2 else 0) +
      δ * (2 / log s) * (s * r ^ n + 1 / s * (n * r ^ n)) := by
    intro n
    have hp1 : r ^ (2 * n) ≤ r ^ n := pow_le_pow_of_le_one hr0 hr1.le (by omega)
    have hp0 : 0 ≤ r ^ n := pow_nonneg hr0 n
    split_ifs with hn
    · have : 0 ≤ δ * (2 / log s) * (s * r ^ n + 1 / s * (n * r ^ n)) := by positivity
      have h5 : r ^ (2 * n) ≤ 1 := pow_le_one₀ hr0 hr1.le
      nlinarith [sq_nonneg (e n)]
    · have h5 := he n (not_lt.1 hn)
      have h6 := mul_le_mul_of_nonneg_left (sqrt_div_log_le hs (h3.trans (not_lt.1 hn))) hδ
      calc e n ^ 2 * r ^ (2 * n) ≤ (δ * (2 / log s * (s + n / s))) * r ^ n :=
            mul_le_mul (h5.trans h6) hp1 (pow_nonneg hr0 _) (by positivity)
        _ = _ := by ring
  refine ((Summable.of_nonneg_of_le (fun n => by positivity) hle H4.summable).tsum_le_tsum hle
    H4.summable).trans ?_
  rw [H4.tsum_eq]
  have h7 : ∑ n ∈ range n₀, (if n < n₀ then e n ^ 2 else 0) = ∑ n ∈ range n₀, e n ^ 2 :=
    sum_congr rfl fun n hn => if_pos (mem_range.1 hn)
  rw [h7]
  gcongr
  have h8 : 1 - r = 1 / s ^ 2 := by rw [hr]; ring
  have h9 : s * (1 - r)⁻¹ + 1 / s * (r / (1 - r) ^ 2) ≤ 2 * s ^ 3 := by
    rw [h8]
    have : s * (1 / s ^ 2)⁻¹ + 1 / s * (r / (1 / s ^ 2) ^ 2) = s ^ 3 + r * s ^ 3 := by
      field_simp
    rw [this]
    have : 0 < s ^ 3 := by positivity
    nlinarith
  calc _ ≤ δ * (2 / log s) * (2 * s ^ 3) := by gcongr
    _ = _ := by ring

/-- The lower bound for `f (r ^ 2)`. -/
theorem le_sq_tsum {a R S : ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (ha : Gr a)
    (hR : ∀ n, R n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) (hRg : Gr R)
    (hS : ∀ n, S n = ∑ k ∈ range (n + 1), R k) (hSg : Gr S)
    (hK : ∀ n : ℕ, c / 2 * n - K ≤ S n) {s : ℝ} (hs : 2 ≤ s) (hsK : 16 * K ≤ c * s ^ 2) :
    c * s ^ 2 / 16 ≤ (∑' n, a n * ((1 - 1 / s ^ 2) ^ 2) ^ n) ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hd : 0 < 1 / s ^ 2 := by positivity
  have hd1 : 1 / s ^ 2 ≤ 1 / 4 := by gcongr; nlinarith
  set d := 1 / s ^ 2 with hdd
  set x := (1 - d) ^ 2 with hx
  have hx0 : 9 / 16 ≤ x := by nlinarith
  have hx1 : 0 < 1 - x := by nlinarith
  have hx2 : 1 - x ≤ 2 * d := by nlinarith
  have hxn : ‖x‖ < 1 := by rw [Real.norm_of_nonneg (by linarith)]; linarith
  have hz : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have h1 := (sq_identity R S c ha hR hRg hS hSg hz).1
  rw [G_ofReal, G_ofReal] at h1
  have h2 : ∑' n, S n * x ^ n = (∑' n, a n * x ^ n) ^ 2 * (1 - x)⁻¹ := by exact_mod_cast h1
  have H0 := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ x) (by linarith)).mul_left K
  have H1 := (hasSum_coe_mul_geometric_of_norm_lt_one hxn).mul_left (c / 2)
  have hSs : Summable fun n => S n * x ^ n := by
    refine Summable.of_norm ((hSg.summable (by linarith : 0 ≤ x) (by linarith)).congr fun n => ?_)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (by linarith : 0 ≤ x), Real.norm_eq_abs]
  have h3 := (H1.sub H0).summable.tsum_le_tsum (fun n => by
    have := mul_le_mul_of_nonneg_right (hK n) (pow_nonneg (by linarith : 0 ≤ x) n)
    linarith) hSs
  rw [(H1.sub H0).tsum_eq, h2] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 hx1.le
  have h5 : (c / 2 * (x / (1 - x) ^ 2) - K * (1 - x)⁻¹) * (1 - x) = c / 2 * (x / (1 - x)) - K := by
    field_simp
  rw [h5, mul_assoc _ (1 - x)⁻¹, inv_mul_cancel₀ hx1.ne', mul_one] at h4
  have h6 : 9 / 32 * s ^ 2 ≤ x / (1 - x) := by
    rw [le_div_iff₀ hx1]
    have : s ^ 2 * d = 1 := by rw [hdd]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg s)]
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c / 2)
  nlinarith

/-- The lower bound for the left side of `integral_ineq`. -/
theorem le_tsum_sq (A : Set ℕ) {m : ℕ} {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4)
    (hm : 4 * (m * d) ≤ 1) :
    (∑' n, ind A n * ((1 - d) ^ 2) ^ n) * ((m : ℝ) / 2) ≤
      ∑' n, (∑ p ∈ antidiagonal n, ind A p.1 * block m p.2) ^ 2 * (1 - d) ^ (2 * n) := by
  set x := (1 - d) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by nlinarith
  have hz : ‖(x : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hx0]
  set h := fun n : ℕ => ∑ p ∈ antidiagonal n, ind A p.1 * block m p.2
  have h01 : ∀ n, ∃ N : ℕ, h n = N ∧ N ≤ n + 1 := by
    intro n
    classical
    refine ⟨#{p ∈ antidiagonal n | p.1 ∈ A ∧ p.2 < m}, ?_,
      (card_filter_le _ _).trans (by simp)⟩
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun p _ => ?_
    unfold ind block
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 < m <;> simp [h1, h2]
  have hhg : Gr h := gr_of_le fun n => by
    obtain ⟨N, hN, hN'⟩ := h01 n
    have : (N : ℝ) ≤ n + 1 := by exact_mod_cast hN'
    rw [hN, abs_of_nonneg (Nat.cast_nonneg N)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hhg2 : Gr fun n => h n ^ 2 := gr_of_le fun n => by
    obtain ⟨N, hN, hN'⟩ := h01 n
    have : (N : ℝ) ≤ n + 1 := by exact_mod_cast hN'
    rw [hN, abs_of_nonneg (by positivity)]
    gcongr
  have hs1 : Summable fun n => h n * x ^ n := (hhg.summable hx0 hx1).congr fun n => by
    obtain ⟨N, hN, -⟩ := h01 n
    rw [hN, abs_of_nonneg (Nat.cast_nonneg N)]
  have hs2 : Summable fun n => h n ^ 2 * x ^ n := (hhg2.summable hx0 hx1).congr fun n => by
    rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : (∑' n, ind A n * x ^ n) * ∑ n ∈ range m, x ^ n = ∑' n, h n * x ^ n := by
    have := G_mul (gr_ind A) (gr_block m) hz
    rw [G_block, G_ofReal, G_ofReal] at this
    exact_mod_cast this
  have h2 : (m : ℝ) / 2 ≤ ∑ n ∈ range m, x ^ n := by
    have h3 : 1 / 2 ≤ x ^ m := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2 * d)) m
      have h4 : (1 + -(2 * d)) ^ m ≤ x ^ m := pow_le_pow_left₀ (by linarith) (by nlinarith) m
      nlinarith
    calc (m : ℝ) / 2 = ∑ n ∈ range m, (1 / 2 : ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum fun n hn =>
        h3.trans (pow_le_pow_of_le_one hx0 hx1.le (mem_range.1 hn).le)
  have h5 : 0 ≤ ∑' n, ind A n * x ^ n := tsum_nonneg fun n => by
    unfold ind; split_ifs <;> positivity
  calc _ ≤ (∑' n, ind A n * x ^ n) * ∑ n ∈ range m, x ^ n := by gcongr
    _ = ∑' n, h n * x ^ n := h1
    _ ≤ ∑' n, h n ^ 2 * x ^ n := hs1.tsum_le_tsum (fun n => by
        obtain ⟨N, hN, -⟩ := h01 n
        have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero N
        rw [hN]
        gcongr) hs2
    _ = _ := tsum_congr fun n => by rw [hx, ← pow_mul]

/-- The counts of `A` are the convolution square of its indicator function. -/
theorem sumRep_eq (A : Set ℕ) (n : ℕ) :
    (sumRep A n : ℝ) = ∑ p ∈ antidiagonal n, ind A p.1 * ind A p.2 := by
  classical
  rw [sumRep_def, card_filter]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  unfold ind
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2]

theorem sumRep_le (A : Set ℕ) (n : ℕ) : (sumRep A n : ℝ) ≤ n + 1 := by
  classical
  rw [sumRep_def]
  exact_mod_cast (card_filter_le _ _).trans (by simp)

/-- The choice of constants at the end of the proof. -/
theorem arith {c p η δ s l m F W K₁ : ℝ} (hp0 : 0 < p) (hpc : p ^ 2 = c)
    (hη : η = 1 / (384 * p)) (hδ : δ = η * p ^ 2 / 10240) (hs1 : 1 ≤ s) (hl0 : 0 < l)
    (hls : l ≤ s) (hm0 : 0 < m) (hm1' : m * l ≤ η * s) (hm2' : η * s ≤ 2 * m * l)
    (hsK₁ : K₁ ≤ s * δ) (hWK : W ≤ K₁ + 4 * δ * s ^ 3 / l) (hF : p * s / 4 ≤ F)
    (hle : F * (m / 2) ≤ 6 * c * m ^ 2 * (2 * l) + p / 32 * s * m + (p / 32 * s)⁻¹ * W) :
    False := by
  have hc : 0 < c := by rw [← hpc]; positivity
  have hs0 : 0 < s := by linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hs3l : s ≤ s ^ 3 / l := by
    rw [le_div_iff₀ hl0]
    calc s * l ≤ s * s := by gcongr
      _ ≤ s * s * s := le_mul_of_one_le_right (by positivity) hs1
      _ = s ^ 3 := by ring
  have hsm : s ^ 3 / l ≤ 2 * m * s ^ 2 / η := by
    rw [div_le_div_iff₀ hl0 hη0]
    calc s ^ 3 * η = s ^ 2 * (η * s) := by ring
      _ ≤ s ^ 2 * (2 * m * l) := by gcongr
      _ = 2 * m * s ^ 2 * l := by ring
  have hW : W ≤ 5 * δ * (2 * m * s ^ 2 / η) := by
    have h1 : 4 * δ * s ^ 3 / l = 4 * δ * (s ^ 3 / l) := by ring
    have h2 := mul_le_mul_of_nonneg_left hs3l hδ0.le
    have h3 := mul_le_mul_of_nonneg_left hsm hδ0.le
    have h4 : W ≤ K₁ + 4 * δ * s ^ 3 / l := hWK
    linarith
  have hW' : (p / 32 * s)⁻¹ * W ≤ p * s * m / 32 := by
    refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans (le_of_eq ?_)
    rw [hδ]
    field_simp
    norm_num
  have hmain : 6 * c * m ^ 2 * (2 * l) ≤ p * s * m / 32 := by
    have h1 := mul_le_mul_of_nonneg_left hm1' (by positivity : 0 ≤ 12 * c * m)
    have h2 : 12 * c * m * (η * s) = p * s * m / 32 := by
      rw [hη, ← hpc]; field_simp; norm_num
    linarith
  have hleft : p * s / 4 * (m / 2) ≤ F * (m / 2) := by gcongr
  have hpos : 0 < p * s * m := by positivity
  linarith

/-- **The Erdős–Fuchs theorem**, with the error term squared: the partial sums of the counts of `A`
are not `c n + o(n ^ (1/4) / √(log n))` with `c > 0`. -/
theorem not_small_error (A : Set ℕ) {c : ℝ} (hc : 0 < c)
    (H : ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∑ k ∈ range (n + 1), (sumRep A k : ℝ) - c * n) ^ 2 ≤ δ * (√n / log n)) : False := by
  set R : ℕ → ℝ := fun n => sumRep A n
  set S : ℕ → ℝ := fun n => ∑ k ∈ range (n + 1), R k with hSdef
  have hRg : Gr R := gr_of_le fun n => by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := sumRep_le A n
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith
  have hSg : Gr S := gr_of_le fun n => by
    rw [abs_of_nonneg (sum_nonneg fun k _ => Nat.cast_nonneg _)]
    refine (sum_le_card_nsmul _ _ ((n : ℝ) + 1) fun k hk => ?_).trans
      (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
    have : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
    linarith [sumRep_le A k]
  have hR : ∀ n, R n = ∑ p ∈ antidiagonal n, ind A p.1 * ind A p.2 := sumRep_eq A
  -- a crude lower bound for `S`
  obtain ⟨K, hK⟩ : ∃ K, ∀ n : ℕ, c / 2 * n - K ≤ S n := by
    obtain ⟨n₀, h₀⟩ := H ((c / 2) ^ 2) (by positivity)
    refine ⟨∑ n ∈ range (n₀ + 3), |S n - c * n|, fun n => ?_⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases lt_or_ge n (n₀ + 3) with hn | hn
    · have := single_le_sum (f := fun n : ℕ => |S n - c * n|) (fun _ _ => abs_nonneg _)
        (mem_range.2 hn)
      have h2 := neg_abs_le (S n - c * n)
      nlinarith
    · have hK0 : 0 ≤ ∑ n ∈ range (n₀ + 3), |S n - c * n| := sum_nonneg fun _ _ => abs_nonneg _
      have h1 := h₀ n (by omega)
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      have hln : 1 ≤ log n := by
        rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
      have h2 : √(n : ℝ) / log n ≤ (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        have : √(n : ℝ) ≤ n := by rw [sqrt_le_left hn0]; nlinarith
        nlinarith
      have h3 : (S n - c * n) ^ 2 ≤ (c / 2 * n) ^ 2 := by
        rw [mul_pow]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have := (abs_le_of_sq_le_sq' h3 (by positivity)).1
      linarith
  -- the constants
  set p := √c with hp
  have hp0 : 0 < p := sqrt_pos.2 hc
  have hpc : p ^ 2 = c := sq_sqrt hc.le
  set η := 1 / (384 * p) with hη
  have hη0 : 0 < η := by positivity
  set δ := η * p ^ 2 / 10240 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n₁, h₁⟩ := H δ hδ0
  set K₁ := ∑ n ∈ range (n₁ + 3), (S n - c * n) ^ 2
  -- choose the radius
  obtain ⟨s, hs3, hsK, hsη, hsl, hsK₁⟩ : ∃ s : ℝ, 3 ≤ s ∧ 16 * K / c ≤ s ∧ 4 * η ≤ s ∧
      ‖log s‖ ≤ η * ‖id s‖ ∧ K₁ / δ ≤ s :=
    ((eventually_ge_atTop 3).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((isLittleO_log_id_atTop.def hη0).and (eventually_ge_atTop _))))).exists
  have hs0 : 0 < s := by linarith
  have hl1 : 1 ≤ log s := by
    rw [le_log_iff_exp_le hs0]; linarith [exp_one_lt_d9]
  have hl0 : 0 < log s := by linarith
  have hls : log s ≤ s := (log_le_sub_one_of_pos hs0).trans (by linarith)
  rw [Real.norm_of_nonneg hl0.le, id, Real.norm_of_nonneg hs0.le] at hsl
  rw [div_le_iff₀ hc] at hsK
  rw [div_le_iff₀ hδ0] at hsK₁
  have hone : 1 ≤ η * s / log s := by rwa [le_div_iff₀ hl0, one_mul]
  set m := ⌊η * s / log s⌋₊
  have hm1 : (m : ℝ) ≤ η * s / log s := Nat.floor_le (by positivity)
  have hm2 : η * s / log s ≤ 2 * m := by
    have h1 := Nat.lt_floor_add_one (η * s / log s)
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_floor_iff _).2 hone
    change _ < (m : ℝ) + 1 at h1
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1' : m * log s ≤ η * s := (le_div_iff₀ hl0).1 hm1
  have hm2' : η * s ≤ 2 * m * log s := (div_le_iff₀ hl0).1 hm2
  have hd : 0 < 1 / s ^ 2 := by positivity
  have hd' : 1 / s ^ 2 ≤ 1 / 4 := by gcongr; nlinarith
  have hmd : 4 * (m * (1 / s ^ 2)) ≤ 1 := by
    rw [mul_one_div, ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith
  -- the two sides
  have L1 := le_tsum_sq A hd hd' hmd
  have L2 := le_sq_tsum hc (gr_ind A) hR hRg (fun _ => rfl) hSg hK (by linarith : 2 ≤ s)
    (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ s) (mul_pos hs0 hc).le])
  have L3 := integral_ineq hc (gr_ind A) hR hRg (fun _ => rfl) hSg m hd hd'
    (by positivity : 0 < p / 32 * s)
  have L4 := tsum_sq_le (e := fun n => S n - c * n) hδ0.le (by omega : 3 ≤ n₁ + 3)
    (fun n hn => h₁ n (by omega)) (by linarith : 2 ≤ s)
  set F := ∑' n, ind A n * ((1 - 1 / s ^ 2) ^ 2) ^ n
  have hF0 : 0 ≤ F := tsum_nonneg fun n => by unfold ind; split_ifs <;> positivity
  have hF : p * s / 4 ≤ F := by
    refine (abs_le_of_sq_le_sq' ?_ hF0).2
    rw [div_pow, mul_pow, hpc]
    linarith
  have hlog : log (1 / (1 / s ^ 2)) = 2 * log s := by rw [one_div_one_div, log_pow]; norm_num
  rw [hlog] at L3
  set W := ∑' n, (S n - c * n) ^ 2 * (1 - 1 / s ^ 2) ^ (2 * n)
  exact arith hp0 hpc hη hδ (by linarith) hl0 hls hm0 hm1' hm2' hsK₁ L4 hF (L1.trans L3)

/-- Erdős Problem 763, the statement of FC's `erdos_763.variants.erdos_fuchs` written out. -/
theorem erdos_fuchs : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), sumRep A n : ℝ) - c * N) =o[atTop]
      fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N) := by
  rintro ⟨A, c, hc, h⟩
  refine not_small_error A hc fun δ hδ => ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.def (sqrt_pos.2 hδ))
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hn₀ n (by omega)) 2
  have hl : 0 ≤ log n := log_natCast_nonneg n
  have h2 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √n := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n), sqrt_eq_rpow]; norm_num
  rwa [mul_pow, sq_sqrt hδ.le, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, div_pow,
    sq_sqrt hl, h2] at h1

/-- Erdős Problem 763, the statement of FC's `erdos_763` written out: the error is not bounded. -/
theorem erdos_763 : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), sumRep A n : ℝ) - c * N) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
  rintro ⟨A, c, hc, h⟩
  refine not_small_error A hc fun δ hδ => ?_
  obtain ⟨C, hC⟩ := h.bound
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def
    (by positivity : 0 < δ / (C ^ 2 + 1))).natCast_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hC.and hlog)
  refine ⟨n₀ + 2, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n (by omega)
  have hl : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [norm_one, mul_one] at h1
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Real.norm_eq_abs, sq_abs] at h3
  rw [← sqrt_eq_rpow, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (sqrt_nonneg _),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
  refine h3.trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hl]
  nlinarith

end ErdosSwarm.Erdos763
