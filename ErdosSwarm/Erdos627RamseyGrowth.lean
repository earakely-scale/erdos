import ErdosSwarm.Erdos627RamseyThreshold

/-!
# Off-diagonal Ramsey growth for Erdős problem 627

Under the product comparison and the diagonal growth limit of the conditional variant,
`log₂ R(a+1,b+1) ≤ c √(ab) + D` for each positive `c` above the diagonal growth rate.
The constant `D` is uniform in both arguments. When one argument stays small, the
Erdős–Szekeres binomial estimate supplies a polynomial bound in `ab+1`.

Conversely, an eventual bound `f(n) ≤ C · n/(log₂ n)²` gives the uniform
off-diagonal estimate with slope `√C`, by evaluating it one vertex below
the Ramsey threshold.
-/

namespace ErdosSwarm.Erdos627

open Filter Real SimpleGraph
open scoped Topology

private lemma exists_add_const_of_eventually_le {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ A : ℝ, ∀ n, f n ≤ g n + A := by
  have hsub : ∀ᶠ n in atTop, f n - g n ≤ 0 := h.mono fun n hn => sub_nonpos.mpr hn
  obtain ⟨A, hA⟩ := (isBoundedUnder_of_eventually_le hsub).bddAbove_range
  exact ⟨A, fun n => by linarith only [hA (Set.mem_range_self n)]⟩

private lemma monotone_logb_two_natCast : Monotone (fun n : ℕ => logb 2 (n : ℝ)) := by
  intro m n h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [logb] using div_nonneg (log_natCast_nonneg n) (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  · exact logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

private lemma classicalRamsey_succ_succ_le_pow {a b J : ℕ} (h : min a b ≤ J) :
    classicalRamsey (a + 1) (b + 1) ≤ (a * b + 1) ^ J := by
  have hbinom : classicalRamsey (a + 1) (b + 1) ≤ (a + b).choose a := by
    apply (classicalRamsey_le_iff _ _ _).2
    intro G
    by_cases ha : a + 1 ≤ G.cliqueNum
    · exact Or.inl ha
    · exact Or.inr (indepNum_ge_of_cliqueNum_le G (by omega : G.cliqueNum ≤ a) (by simp))
  have hpow (u v : ℕ) (hu : u ≤ J) : (u + v).choose u ≤ (u * v + 1) ^ J := by
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · simp
    calc
      (u + v).choose u ≤ (v + 1) ^ u := by
        simpa only [Nat.add_comm v u] using Nat.choose_add_le_add_one_pow v u
      _ ≤ (u * v + 1) ^ u := Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_mul_of_pos_left v hu0)) _
      _ ≤ (u * v + 1) ^ J := Nat.pow_le_pow_right (Nat.succ_pos _) hu
  apply hbinom.trans
  rcases min_le_iff.mp h with ha | hb
  · exact hpow a b ha
  · rw [Nat.choose_symm_add, Nat.add_comm a b, Nat.mul_comm a b]
    exact hpow b a hb

private lemma exists_mul_logb_add_one_le_sqrt (J : ℕ) (hJ : 0 < (J : ℝ)) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ n : ℕ, J * logb 2 ((n : ℝ) + 1) ≤ c * √(n : ℝ) + B := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < c * log 2 / J by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, J * logb 2 (n : ℝ) ≤ c * √(n : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
    change ‖log (n : ℝ)‖ ≤ c * log 2 / J * ‖(n : ℝ) ^ (1 / (2 : ℝ))‖ at hn
    rw [norm_of_nonneg (log_natCast_nonneg n), ← sqrt_eq_rpow, norm_of_nonneg (sqrt_nonneg _)] at hn
    rw [logb, ← mul_div_assoc, div_le_iff₀ hlog]
    calc
      (J : ℝ) * log n ≤ J * (c * log 2 / J * √(n : ℝ)) := mul_le_mul_of_nonneg_left hn hJ.le
      _ = c * √(n : ℝ) * log 2 := by field_simp
  obtain ⟨B, hB⟩ := exists_add_const_of_eventually_le hev
  refine ⟨B + c, fun n => ?_⟩
  have hs : √((n : ℝ) + 1) ≤ √(n : ℝ) + 1 := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n), sqrt_nonneg (n : ℝ)]
  have hn := hB (n + 1)
  push_cast at hn
  linarith only [hn, mul_le_mul_of_nonneg_left hs hc.le]

/-- Under the product comparison and the diagonal Ramsey growth limit, every positive
`c > ℓ` bounds `log₂ R(a+1,b+1)` by `c √(ab)` up to a single additive constant. -/
theorem exists_logb_classicalRamsey_le_of_tendsto_diagonalRamsey (ℓ : ℝ)
    (hR : ∀ s t k : ℕ, s * t ≤ k ^ 2 → classicalRamsey s t ≤ diagonalRamsey k)
    (hlim : Tendsto (fun k : ℕ ↦ logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ))
    {c : ℝ} (hc : 0 < c) (hℓc : ℓ < c) :
    ∃ D : ℝ, ∀ a b : ℕ, logb 2 (classicalRamsey (a + 1) (b + 1) : ℝ) ≤ c * √((a : ℝ) * b) + D := by
  obtain ⟨d, hd, hdc⟩ := exists_between (max_lt hℓc hc)
  have hd0 : 0 < d := (le_max_right ℓ 0).trans_lt hd
  have hℓd : ℓ < d := (le_max_left ℓ 0).trans_lt hd
  have hdiag : ∀ᶠ k : ℕ in atTop, logb 2 (diagonalRamsey k : ℝ) ≤ d * k := by
    filter_upwards [(tendsto_order.1 hlim).2 d hℓd, eventually_gt_atTop (0 : ℕ)] with k hk hk0
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hk0)).1 hk).le
  obtain ⟨A, hA⟩ := exists_add_const_of_eventually_le hdiag
  obtain ⟨J, hJ⟩ := exists_nat_gt (d / (c - d))
  have hgap := sub_pos.mpr hdc
  obtain ⟨B, hB⟩ := exists_mul_logb_add_one_le_sqrt J ((div_pos hd0 hgap).trans hJ) hc
  refine ⟨max (d + A) B, fun a b => ?_⟩
  by_cases hsmall : min a b ≤ J
  · have h := monotone_logb_two_natCast (classicalRamsey_succ_succ_le_pow hsmall)
    simp only [Nat.cast_pow, logb_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
    have hab := hB (a * b)
    rw [Nat.cast_mul] at hab
    exact (h.trans hab).trans (add_le_add le_rfl (le_max_right _ _))
  -- For large indices, d(x+1) ≤ cx absorbs both shifts before rounding the square root.
  have hfactor (x : ℕ) (hx : J ≤ x) : d * ((x : ℝ) + 1) ≤ c * x := by
    have hx' : d / (c - d) ≤ x := hJ.le.trans (Nat.cast_le.mpr hx)
    linarith only [(div_le_iff₀ hgap).1 hx']
  let S : ℝ := ((a : ℝ) + 1) * ((b : ℝ) + 1)
  let k := ⌈√S⌉₊
  have hprod : (a + 1) * (b + 1) ≤ k ^ 2 := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    exact (sqrt_le_left (Nat.cast_nonneg k)).1 (Nat.le_ceil √S)
  have hs : d * √S ≤ c * √((a : ℝ) * b) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    dsimp only [S]
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    linarith only [mul_le_mul (hfactor a (by omega)) (hfactor b (by omega))
      (by positivity) (by positivity)]
  calc
    _ ≤ logb 2 (diagonalRamsey k : ℝ) := monotone_logb_two_natCast (hR _ _ _ hprod)
    _ ≤ d * (k : ℝ) + A := hA k
    _ ≤ d * (√S + 1) + A := by
      gcongr
      exact (Nat.ceil_lt_add_one (sqrt_nonneg S)).le
    _ ≤ c * √((a : ℝ) * b) + (d + A) := by linarith only [hs]
    _ ≤ _ := add_le_add le_rfl (le_max_left _ _)

/-- Any eventual upper coefficient `C ≥ 0` for the maximum chromatic-to-clique ratio
gives a uniform bound `log₂ R(a+1,b+1) ≤ √C · √(ab) + D` for all `a,b`. -/
theorem exists_logb_classicalRamsey_le_of_eventually_upper {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ᶠ n : ℕ in atTop,
      _root_.Erdos627.maxChromaticCliqueRatio n ≤ C * ((n : ℝ) / logb 2 n ^ 2)) :
    ∃ D : ℝ, ∀ a b : ℕ, logb 2 (classicalRamsey (a + 1) (b + 1) : ℝ) ≤
      √C * √((a : ℝ) * b) + D := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hupper
  let M := max N 2
  refine ⟨max 1 (logb 2 (M : ℝ)), fun a b => ?_⟩
  generalize hR : classicalRamsey (a + 1) (b + 1) = R
  by_cases hsmall : R ≤ M
  · exact (monotone_logb_two_natCast hsmall).trans
      ((le_max_right 1 _).trans (le_add_of_nonneg_left (by positivity)))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R ≠ 0 by omega)
  have hnM : M ≤ n := by omega
  have hn₂ : 2 ≤ n := (le_max_right N 2).trans hnM
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ := zero_lt_one.trans hn₁
  have hlog := logb_pos one_lt_two hn₁
  -- At n = R−1 the finite lower bound and the eventual upper bound both apply.
  have hbound : logb 2 (n : ℝ) ≤ √C * √((a : ℝ) * b) := by
    rw [← sqrt_mul hC]
    apply le_sqrt_of_sq_le
    refine le_of_mul_le_mul_left (a := (n : ℝ)) ?_ hn₀
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).1
    calc
      (n : ℝ) ≤ _root_.Erdos627.maxChromaticCliqueRatio n * ((a : ℝ) * b) :=
        card_le_maxChromaticCliqueRatio_mul_of_lt_classicalRamsey (by omega)
      _ ≤ (C * ((n : ℝ) / logb 2 n ^ 2)) * ((a : ℝ) * b) :=
        mul_le_mul_of_nonneg_right (hN n ((le_max_left N 2).trans hnM)) (by positivity)
      _ = (n : ℝ) * (C * ((a : ℝ) * b)) / logb 2 n ^ 2 := by ring
  calc
    logb 2 ((n + 1 : ℕ) : ℝ) ≤ logb 2 ((2 * n : ℕ) : ℝ) :=
      monotone_logb_two_natCast (by omega)
    _ = 1 + logb 2 n := by
      push_cast
      rw [logb_mul (by norm_num) hn₀.ne', logb_self_eq_one one_lt_two]
    _ ≤ _ := by linarith only [hbound, le_max_left 1 (logb 2 (M : ℝ))]

end ErdosSwarm.Erdos627
