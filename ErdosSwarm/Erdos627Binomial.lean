import ErdosSwarm.Erdos627

/-!
# A binomial estimate for the Ramsey bound in Erdős problem 627

The binomial theorem bounds `(a + b).choose a` by the exponential of
`(a + b) log(a + b) - a log a - b log b`. For positive indices, dividing this
exponent by `√(a b)` gives a function of `b / a` whose maximum is `2 log 2`.
-/

namespace ErdosSwarm.Erdos627

open Real

private lemma log_slope_nonpos {t : ℝ} (ht : 1 ≤ t) :
    (t - 1) * log (1 + t) - t * log t ≤ 0 := by
  let g (x : ℝ) := (x - 1) * log (1 + x) - x * log x
  have hd (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt g (log (1 + x) - log x - 2 / (1 + x)) x := by
    have hx0 : 0 < x := by linarith
    have hsum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    convert! (((hasDerivAt_id x).sub_const 1).mul (hsum.log (by positivity))).sub
      ((hasDerivAt_id x).mul (hasDerivAt_log hx0.ne')) using 1
    dsimp
    field_simp
    ring
  have hg : AntitoneOn g (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hx1 : 1 ≤ x := interior_subset hx
    have hx0 : 0 < x := by linarith
    have hxsum : 0 < 1 + x := by positivity
    -- The logarithm bound gives g' ≤ 1/x - 2/(1+x) ≤ 0 on [1, ∞).
    rw [(hd x hx1).deriv, sub_nonpos, ← log_div hxsum.ne' hx0.ne']
    calc
      log ((1 + x) / x) ≤ (1 + x) / x - 1 := log_le_sub_one_of_pos (div_pos hxsum hx0)
      _ = 1 / x := by field_simp; ring
      _ ≤ 2 / (1 + x) := (div_le_div_iff₀ hx0 hxsum).2 (by linarith)
  simpa [g] using hg (show (1 : ℝ) ∈ Set.Ici 1 by simp) ht ht

private lemma entropy_le_sqrt {t : ℝ} (ht : 1 ≤ t) :
    (1 + t) * log (1 + t) - t * log t ≤ (2 * log 2) * √t := by
  let H (x : ℝ) := (1 + x) * log (1 + x) - x * log x
  have hd (x : ℝ) (hx : 1 ≤ x) : HasDerivAt H (log (1 + x) - log x) x := by
    have hx0 : 0 < x := by linarith
    have hsum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    convert! (hsum.mul (hsum.log (by positivity))).sub
      ((hasDerivAt_id x).mul (hasDerivAt_log hx0.ne')) using 1
    dsimp
    field_simp
    ring
  let F (x : ℝ) := H x / √x
  have hdF (x : ℝ) (hx : 1 ≤ x) : HasDerivAt F
      (((log (1 + x) - log x) * √x - H x * (1 / (2 * √x))) / (√x) ^ 2) x := by
    have hx0 : 0 < x := by linarith
    exact (hd x hx).div (hasDerivAt_sqrt hx0.ne') (sqrt_pos.2 hx0).ne'
  -- Multiplication by the positive factor 2 x √x gives the sign from log_slope_nonpos.
  have hF : AntitoneOn F (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · exact fun x hx => (hdF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hdF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hx1 : 1 ≤ x := interior_subset hx
    have hx0 : 0 < x := by linarith
    rw [(hdF x hx1).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [mul_one_div, sub_nonpos, le_div_iff₀ (by positivity)]
    calc
      (log (1 + x) - log x) * √x * (2 * √x) = 2 * x * (log (1 + x) - log x) := by
        linear_combination 2 * (log (1 + x) - log x) * sq_sqrt hx0.le
      _ ≤ H x := by dsimp [H]; linarith only [log_slope_nonpos hx1]
  have h := hF (show (1 : ℝ) ∈ Set.Ici 1 by simp) ht ht
  apply (div_le_iff₀ (sqrt_pos.2 (lt_of_lt_of_le zero_lt_one ht))).1
  simpa [F, H, one_add_one_eq_two] using h

private lemma choose_add_le_exp_of_le {a b : ℕ} (hab : a ≤ b) :
    (((a + b).choose a : ℕ) : ℝ) ≤ exp ((2 * log 2) * √((a : ℝ) * b)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have ha0 : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  let t : ℝ := (b : ℝ) / a
  have ht : 1 ≤ t := (one_le_div ha0).2 (by exact_mod_cast hab)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hat : (a : ℝ) * t = b := by dsimp [t]; field_simp
  have hterm : (((a + b).choose a : ℕ) : ℝ) * t ^ b ≤ (1 + t) ^ (a + b) := by
    rw [add_pow]
    simpa [mul_comm] using
      (Finset.single_le_sum (f := fun k => (1 : ℝ) ^ k * t ^ (a + b - k) * (a + b).choose k)
        (fun k _ => by positivity) (show a ∈ Finset.range (a + b + 1) by simp))
  have hsqrt : (a : ℝ) * √t = √((a : ℝ) * b) := by
    calc
      (a : ℝ) * √t = √((a : ℝ) ^ 2 * t) := by rw [sqrt_mul (sq_nonneg _), sqrt_sq ha0.le]
      _ = √((a : ℝ) * b) := by rw [← hat, sq, mul_assoc]
  calc
    (((a + b).choose a : ℕ) : ℝ) ≤ exp (((a : ℝ) + b) * log (1 + t) - b * log t) := by
      rw [exp_sub, ← Nat.cast_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
        exp_log ht0, le_div_iff₀ (pow_pos ht0 b)]
      exact hterm
    _ ≤ exp ((2 * log 2) * √((a : ℝ) * b)) := by
      apply exp_le_exp.mpr
      calc
        ((a : ℝ) + b) * log (1 + t) - b * log t =
            a * ((1 + t) * log (1 + t) - t * log t) := by rw [← hat]; ring
        _ ≤ a * ((2 * log 2) * √t) := mul_le_mul_of_nonneg_left (entropy_le_sqrt ht) ha0.le
        _ = (2 * log 2) * √((a : ℝ) * b) := by rw [← hsqrt]; ring

/-- A binomial coefficient with complementary indices `a,b` is at most `4 ^ √(a b)`. -/
theorem choose_add_le_exp_two_log_two (a b : ℕ) :
    (((a + b).choose a : ℕ) : ℝ) ≤ exp ((2 * log 2) * √((a : ℝ) * b)) := by
  rcases le_total a b with hab | hba
  · exact choose_add_le_exp_of_le hab
  · rw [Nat.choose_symm_add, add_comm a b, mul_comm (a : ℝ) b]
    exact choose_add_le_exp_of_le hba

/-- The Ramsey threshold for a clique of size `k+1` or an independent set of size
`t` is at most `2 ^ L` whenever `2 * √(k * (t-1)) ≤ L`. -/
theorem choose_add_sub_one_le_two_rpow (k t : ℕ) (ht : 0 < t) (L : ℝ)
    (h : 2 * √((k : ℝ) * ((t - 1 : ℕ) : ℝ)) ≤ L) :
    (((k + t - 1).choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
  rw [show k + t - 1 = k + (t - 1) by omega, rpow_def_of_pos (by norm_num)]
  refine (choose_add_le_exp_two_log_two k (t - 1)).trans (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left h (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

end ErdosSwarm.Erdos627
