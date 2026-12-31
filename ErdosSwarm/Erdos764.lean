import ErdosSwarm.Erdos763
import Mathlib

/-!
# Erdős Problem 764: three summands

For `A ⊆ ℕ` let `r n = tripleRep A n`, the number of `(a, b, c) ∈ A³` with `a + b + c = n`. If `c > 0`
then `∑ n ≤ N, r n` is not `c N + o(N ^ (1/4) / √(log N))` (`vaughan`), so it is not `c N + O(1)`
(`erdos_764`).

The proof is the one for two summands in `ErdosSwarm.Erdos763`, whose lemmas are used here. With
`f z = ∑ a ∈ A, z ^ a` and the power series `E` of the error term, `f³ = (1 - z) E + c z / (1 - z)`.
Multiply by `q²` with `q = 1 + z + ⋯ + z ^ (m - 1)` and integrate the absolute value over the circle of
radius `1 - d`. The right side is bounded as before. On the left side
`|f|³ ≥ (3/2) v |f|² - v³ / 2` for every `v ≥ 0`, so Parseval's identity for `f q` and `q` bounds it
from below (`integral_ineq`). With `v² = f (x) / 2`, `x = (1 - d) ^ 2`, this is `v³ m`, of order `m / √d`
again.
-/

namespace ErdosSwarm.Erdos764

open scoped Set AdditiveCombinatorics in
/-- The number of representations of `n` as an ordered sum of three elements of `A`, defined as FC's
`Erdos764.tripleRep`. -/
noncomputable def tripleRep (A : Set ℕ) : ℕ → ℕ := 𝟙_A ∗ 𝟙_A ∗ 𝟙_A

open Finset Filter MeasureTheory Real AdditiveCombinatorics Asymptotics
open ErdosSwarm.Erdos763 (G pt Gr block ind norm_pt continuous_pt continuous_G parseval gr_block gr_ind
  gr_nat gr_one gr_of_le G_mul G_one G_block G_ofReal integral_inv_norm_le)

/-- `f³ = (1 - z) E + c z / (1 - z)`. -/
theorem cube_identity (Q R S : ℕ → ℝ) (c : ℝ) {a : ℕ → ℝ} (ha : Gr a)
    (hQ : ∀ n, Q n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) (hQg : Gr Q)
    (hR : ∀ n, R n = ∑ p ∈ antidiagonal n, Q p.1 * a p.2) (hRg : Gr R)
    (hS : ∀ n, S n = ∑ k ∈ range (n + 1), R k) (hSg : Gr S) {z : ℂ} (hz : ‖z‖ < 1) :
    G S z = G a z ^ 3 * (1 - z)⁻¹ ∧
    G a z ^ 3 = (1 - z) * G (fun n => S n - c * n) z + c * z * (1 - z)⁻¹ := by
  have hz1 : (1 : ℂ) - z ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl; simp at hz
  have h1 : G S z = G a z ^ 3 * (1 - z)⁻¹ := by
    rw [pow_succ, pow_two, G_mul ha ha hz, ← (funext hQ : Q = _), G_mul hQg ha hz,
      ← (funext hR : R = _), ← G_one hz, G_mul hRg gr_one hz]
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

/-- The tangent to `y³` at `v`, as a function of `y²`. -/
theorem tangent {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) : 3 / 2 * v * y ^ 2 - v ^ 3 / 2 ≤ y ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (y - v)) (by positivity : 0 ≤ 2 * y + v)]

/-- The integral inequality. -/
theorem integral_ineq {a Q R S : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : Gr a)
    (hQ : ∀ n, Q n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) (hQg : Gr Q)
    (hR : ∀ n, R n = ∑ p ∈ antidiagonal n, Q p.1 * a p.2) (hRg : Gr R)
    (hS : ∀ n, S n = ∑ k ∈ range (n + 1), R k) (hSg : Gr S) (m : ℕ) {d l v : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 4) (hl : 0 < l) (hv : 0 ≤ v) :
    3 / 2 * v * ∑' n, (∑ p ∈ antidiagonal n, a p.1 * block m p.2) ^ 2 * (1 - d) ^ (2 * n) ≤
      v ^ 3 / 2 * m + 6 * c * m ^ 2 * log (1 / d) + l * m +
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
  have hpt : ∀ t, 3 / 2 * v * ‖G h (pt (1 - d) t)‖ ^ 2 ≤ c * m ^ 2 * ‖1 - pt (1 - d) t‖⁻¹ +
      ((v ^ 3 / 2 + l) * ‖G (block m) (pt (1 - d) t)‖ ^ 2 +
        l⁻¹ * ‖G E (pt (1 - d) t)‖ ^ 2) := by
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
    have h1 : G a z ^ 3 * G (block m) z ^ 2 =
        ((1 - z) * G (block m) z) * (G (block m) z * G E z) +
        c * z * (1 - z)⁻¹ * G (block m) z ^ 2 := by
      rw [(cube_identity Q R S c ha hQ hQg hR hRg hS hSg hz).2]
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
    have h4 := mul_le_mul_of_nonneg_right (tangent hv (norm_nonneg (G a z)))
      (sq_nonneg ‖G (block m) z‖)
    rw [← norm_pow (G a z) 3, ← norm_pow (G (block m) z) 2, ← norm_mul, h1, norm_pow] at h4
    rw [← G_mul ha (gr_block m) hz, norm_mul]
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
  have c2 : Continuous fun t => (v ^ 3 / 2 + l) * ‖G (block m) (pt (1 - d) t)‖ ^ 2 := by fun_prop
  have c3 : Continuous fun t => l⁻¹ * ‖G E (pt (1 - d) t)‖ ^ 2 := by fun_prop
  have cg : Continuous fun t => 3 / 2 * v * ‖G h (pt (1 - d) t)‖ ^ 2 :=
    continuous_const.mul (hGh.norm.pow 2)
  have c4 : Continuous fun t => (v ^ 3 / 2 + l) * ‖G (block m) (pt (1 - d) t)‖ ^ 2 +
      l⁻¹ * ‖G E (pt (1 - d) t)‖ ^ 2 := c2.add c3
  have c5 : Continuous fun t => c * m ^ 2 * ‖1 - pt (1 - d) t‖⁻¹ +
      ((v ^ 3 / 2 + l) * ‖G (block m) (pt (1 - d) t)‖ ^ 2 +
        l⁻¹ * ‖G E (pt (1 - d) t)‖ ^ 2) := c1.add c4
  have I := intervalIntegral.integral_mono_on (by linarith [pi_pos] : -π ≤ π)
    (ii cg) (ii c5) fun t _ => hpt t
  rw [intervalIntegral.integral_add (ii c1) (ii c4),
    intervalIntegral.integral_add (ii c2) (ii c3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← P1, ← P2, ← P3] at I
  have hq : ∑' n, block m n ^ 2 * (1 - d) ^ (2 * n) ≤ (m : ℝ) := by
    rw [tsum_eq_sum (s := range m) fun n hn => by simp [block, mem_range.not.1 hn]]
    refine (sum_le_card_nsmul _ _ 1 fun n hn => ?_).trans (by simp)
    simp only [block, mem_range.1 hn, if_true, one_pow, one_mul]
    exact pow_le_one₀ hr hr1.le
  have hlog : 0 ≤ log (1 / d) := log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have h5 := mul_le_mul_of_nonneg_left (integral_inv_norm_le hd hd')
    (by positivity : 0 ≤ c * (m : ℝ) ^ 2)
  have h6 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * π * (v ^ 3 / 2 + l))
  have h7 : 32 * (c * (m : ℝ) ^ 2 * log (1 / d)) ≤
      2 * π * (6 * (c * m ^ 2 * log (1 / d))) := by
    have : 0 ≤ c * (m : ℝ) ^ 2 * log (1 / d) := by positivity
    nlinarith [pi_gt_d2]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * π)
  linarith

/-- The lower bound for `f (r ^ 2)`. -/
theorem le_cube_tsum {a Q R S : ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (ha : Gr a)
    (hQ : ∀ n, Q n = ∑ p ∈ antidiagonal n, a p.1 * a p.2) (hQg : Gr Q)
    (hR : ∀ n, R n = ∑ p ∈ antidiagonal n, Q p.1 * a p.2) (hRg : Gr R)
    (hS : ∀ n, S n = ∑ k ∈ range (n + 1), R k) (hSg : Gr S)
    (hK : ∀ n : ℕ, c / 2 * n - K ≤ S n) {s : ℝ} (hs : 2 ≤ s) (hsK : 16 * K ≤ c * s ^ 2) :
    c * s ^ 2 / 16 ≤ (∑' n, a n * ((1 - 1 / s ^ 2) ^ 2) ^ n) ^ 3 := by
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
  have h1 := (cube_identity Q R S c ha hQ hQg hR hRg hS hSg hz).1
  rw [G_ofReal, G_ofReal] at h1
  have h2 : ∑' n, S n * x ^ n = (∑' n, a n * x ^ n) ^ 3 * (1 - x)⁻¹ := by exact_mod_cast h1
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

/-- The counts of triples are the convolution of the counts of pairs with the indicator function. -/
theorem tripleRep_eq (A : Set ℕ) (n : ℕ) : (tripleRep A n : ℝ) =
    ∑ p ∈ antidiagonal n, (sumRep A p.1 : ℝ) * ind A p.2 := by
  classical
  change ((∑ p ∈ antidiagonal n, sumRep A p.1 * Set.indicatorOne A p.2 : ℕ) : ℝ) = _
  push_cast
  refine sum_congr rfl fun p _ => ?_
  unfold ind
  by_cases h : p.2 ∈ A <;> simp [Set.indicatorOne, h]

theorem tripleRep_le (A : Set ℕ) (n : ℕ) :
    (tripleRep A n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
  rw [tripleRep_eq]
  refine (sum_le_card_nsmul _ _ ((n : ℝ) + 1) fun p hp => ?_).trans
    (le_of_eq (by rw [Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring))
  have h1 : (p.1 : ℝ) ≤ n := by exact_mod_cast HasAntidiagonal.antidiagonal.fst_le hp
  have h2 := ErdosSwarm.Erdos763.sumRep_le A p.1
  have h3 : (0 : ℝ) ≤ sumRep A p.1 := Nat.cast_nonneg _
  unfold ind
  split_ifs <;> linarith

/-- **Vaughan's theorem for three summands**, with the error term squared: the partial sums of
`tripleRep A` are not `c n + o(n ^ (1/4) / √(log n))` with `c > 0`. -/
theorem not_small_error (A : Set ℕ) {c : ℝ} (hc : 0 < c)
    (H : ∀ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∑ k ∈ range (n + 1), (tripleRep A k : ℝ) - c * n) ^ 2 ≤
        δ * (√n / log n)) : False := by
  set Q : ℕ → ℝ := fun n => sumRep A n
  set R : ℕ → ℝ := fun n => tripleRep A n
  set S : ℕ → ℝ := fun n => ∑ k ∈ range (n + 1), R k with hSdef
  have hQg : Gr Q := gr_of_le fun n => by
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := ErdosSwarm.Erdos763.sumRep_le A n
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith
  have hRg : Gr R := gr_of_le fun n => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact tripleRep_le A n
  have hQ : ∀ n, Q n = ∑ p ∈ antidiagonal n, ind A p.1 * ind A p.2 :=
    ErdosSwarm.Erdos763.sumRep_eq A
  have hR : ∀ n, R n = ∑ p ∈ antidiagonal n, Q p.1 * ind A p.2 := tripleRep_eq A
  -- crude bounds for `S`
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ n : ℕ, |S n - c * n| ≤ c / 2 * n + K := by
    obtain ⟨n₀, h₀⟩ := H ((c / 2) ^ 2) (by positivity)
    have hK0 : 0 ≤ ∑ n ∈ range (n₀ + 3), |S n - c * n| := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨∑ n ∈ range (n₀ + 3), |S n - c * n|, hK0, fun n => ?_⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rcases lt_or_ge n (n₀ + 3) with hn | hn
    · have := single_le_sum (f := fun n : ℕ => |S n - c * n|) (fun _ _ => abs_nonneg _)
        (mem_range.2 hn)
      have h2 : 0 ≤ c / 2 * n := by positivity
      linarith
    · have h1 := h₀ n (by omega)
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
      have := abs_le_of_sq_le_sq h3 (by positivity)
      linarith
  have hSg : Gr S := ⟨2 * c + K, fun n => by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := hK n
    have h2 : |S n| ≤ |S n - c * n| + c * n := by
      have := abs_add_le (S n - c * n) (c * n)
      rwa [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ c * n)] at this
    have h3 : (n : ℝ) ≤ (n + 1) ^ 2 := by nlinarith
    have h4 : (1 : ℝ) ≤ (n + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hc.le, mul_le_mul_of_nonneg_left h4 hK0]⟩
  have hK' : ∀ n : ℕ, c / 2 * n - K ≤ S n := fun n => by linarith [(abs_le.1 (hK n)).1]
  -- the constants, those of `Erdos763.arith` for `2 c`
  set p := √(2 * c) with hp
  have hp0 : 0 < p := sqrt_pos.2 (by positivity)
  have hpc : p ^ 2 = 2 * c := sq_sqrt (by positivity)
  set η := 1 / (384 * p) with hη
  have hη0 : 0 < η := by positivity
  set δ := η * p ^ 2 / 10240 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n₁, h₁⟩ := H (δ / 4) (by positivity)
  set K₁ := ∑ n ∈ range (n₁ + 3), (S n - c * n) ^ 2
  -- choose the radius
  obtain ⟨s, hs3, hsK, hsη, hsl, hsK₁⟩ : ∃ s : ℝ, 3 ≤ s ∧ 16 * K / c ≤ s ∧ 4 * η ≤ s ∧
      ‖log s‖ ≤ η * ‖id s‖ ∧ 4 * K₁ / δ ≤ s :=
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
  have L1 := ErdosSwarm.Erdos763.le_tsum_sq A hd hd' hmd
  have L2 := le_cube_tsum hc (gr_ind A) hQ hQg hR hRg (fun _ => rfl) hSg hK' (by linarith : 2 ≤ s)
    (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ s) (mul_pos hs0 hc).le])
  have L4 := ErdosSwarm.Erdos763.tsum_sq_le (e := fun n => S n - c * n) (by positivity : 0 ≤ δ / 4)
    (by omega : 3 ≤ n₁ + 3) (fun n hn => h₁ n (by omega)) (by linarith : 2 ≤ s)
  set F := ∑' n, ind A n * ((1 - 1 / s ^ 2) ^ 2) ^ n
  have hF0 : 0 ≤ F := tsum_nonneg fun n => by unfold ind; split_ifs <;> positivity
  set v := √(F / 2)
  have hv0 : 0 ≤ v := sqrt_nonneg _
  have hvF : F = 2 * v ^ 2 := by rw [sq_sqrt (by positivity)]; ring
  have L3 := integral_ineq hc (gr_ind A) hQ hQg hR hRg (fun _ => rfl) hSg m hd hd'
    (by positivity : 0 < p / 64 * s) hv0
  have hF : p * s / 4 ≤ 4 * v ^ 3 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [div_pow, mul_pow, hpc]
    rw [hvF] at L2
    linarith
  have hlog : log (1 / (1 / s ^ 2)) = 2 * log s := by rw [one_div_one_div, log_pow]; norm_num
  rw [hlog] at L3
  set W := ∑' n, (S n - c * n) ^ 2 * (1 - 1 / s ^ 2) ^ (2 * n)
  have L5 := mul_le_mul_of_nonneg_left L1 (by positivity : 0 ≤ 3 / 2 * v)
  rw [hvF] at L5
  refine ErdosSwarm.Erdos763.arith (W := 4 * W) (K₁ := 4 * K₁) hp0 hpc hη hδ (by linarith) hl0 hls hm0
    hm1' hm2' hsK₁ ?_ hF ?_
  · have : 4 * (4 * (δ / 4) * s ^ 3 / log s) = 4 * δ * s ^ 3 / log s := by ring
    linarith
  · have h1 : (p / 64 * s)⁻¹ * W = 2 * ((p / 32 * s)⁻¹ * W) := by
      rw [show p / 64 * s = p / 32 * s / 2 by ring, inv_div, div_eq_mul_inv]; ring
    rw [h1] at L3
    linarith

/-- Erdős Problem 764, the statement of FC's `erdos_764.variants.vaughan` written out. -/
theorem vaughan : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), tripleRep A n : ℝ) - c * N) =o[atTop]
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

/-- Erdős Problem 764, the statement of FC's `erdos_764` written out: the error is not bounded. -/
theorem erdos_764 : ¬ ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧
    (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), tripleRep A n : ℝ) - c * N) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
  rintro ⟨A, c, hc, h⟩
  refine vaughan ⟨A, c, hc, h.trans_isLittleO ?_⟩
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).natCast_atTop
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h1.def (by positivity : 0 < ε ^ 2), eventually_ge_atTop 2] with n hn hn2
  have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
  have h2 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity), ← h2, ← mul_pow] at hn
  rw [norm_one, Real.norm_of_nonneg (by positivity), ← mul_div_assoc,
    le_div_iff₀ (sqrt_pos.2 hl), one_mul]
  exact sqrt_le_iff.2 ⟨by positivity, hn⟩

end ErdosSwarm.Erdos764
