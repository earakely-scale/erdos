import ErdosSwarm.Erdos5PrimeFreeStarts
import ErdosSwarm.Erdos5EmpiricalLaw
import ErdosSwarm.Erdos5WindowMoments

/-!
# Truncated gap moments from nonempty prime windows

Let `B_N(c)` count the integers `x ∈ [p₀, p_N)` whose window `(x, x + H_N]`, with
`H_N = ⌊c log N⌋`, contains a prime. In the gap `[pₙ, pₙ₊₁)` the window is empty for exactly
`primeGap n - H_N` starts, so `B_N(c) = ∑_{n<N} min (primeGap n) H_N`.

Dividing by `log N`, the term of index `1 ≤ n < N` differs from `min (gₙ) c` by at most
`1 / log N + c (log N - log n) / log N`, where `gₙ = primeGap n / log n`. The index `0` costs
at most `c`. Since `N log N - log N! ≤ N`, averaging gives
`|B_N(c) / (N log N) - (∑_{n<N} min gₙ c) / N| ≤ c / N + (1 + c) / log N`
for `N ≥ 2`, unconditionally. The truncation at `c` makes every term bounded, so no uniform
integrability is needed. Along a weakly convergent subsequence of empirical gap laws, the
normalized count therefore tends to the truncated first moment of the limit law.
-/

open Filter Finset MeasureTheory Real
open scoped Classical Topology

namespace ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

/-- The number of starts `x ∈ [p₀, p_N)` whose window `(x, x + H]` contains a prime. -/
noncomputable def nonemptyWindowStarts (N H : ℕ) : ℕ :=
  ((Ico (nthPrime 0) (nthPrime N)).filter fun x => 1 ≤ primesInWindow x H).card

/-- A window contains a prime exactly when it is not prime-free. -/
theorem one_le_primesInWindow_iff (x H : ℕ) :
    1 ≤ primesInWindow x H ↔ ¬ ∀ q : ℕ, q.Prime → x < q → x + H < q := by
  unfold primesInWindow
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty,
    filter_nonempty_iff]
  simp only [mem_Ioc, not_forall, not_lt]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, hq⟩
    exact ⟨q, hq, h1, h2⟩
  · rintro ⟨q, hq, h1, h2⟩
    exact ⟨q, ⟨h1, h2⟩, hq⟩

/-- In a block of consecutive gaps, the nonempty windows of length `H` number
`∑ min (primeGap n) H`. -/
theorem card_nonemptyWindow_fixed {M N : ℕ} (hMN : M ≤ N) (H : ℕ) :
    ((Ico (nthPrime M) (nthPrime N)).filter fun x => 1 ≤ primesInWindow x H).card =
      ∑ n ∈ Ico M N, min (primeGap n) H := by
  have htotal := card_primeFreeStarts_fixed hMN 0
  rw [filter_true_of_mem (fun x _ q _ h => by simpa using h)] at htotal
  have hempty := card_primeFreeStarts_fixed hMN H
  have hsplit := card_filter_add_card_filter_not
    (s := Ico (nthPrime M) (nthPrime N)) (fun x => 1 ≤ primesInWindow x H)
  have hneg : (Ico (nthPrime M) (nthPrime N)).filter (fun x => ¬ 1 ≤ primesInWindow x H) =
      (Ico (nthPrime M) (nthPrime N)).filter
        (fun x => ∀ q : ℕ, q.Prime → x < q → x + H < q) := by
    refine filter_congr fun x _ => ?_
    rw [one_le_primesInWindow_iff, not_not]
  rw [hneg, hempty, htotal] at hsplit
  have hsum : ∑ n ∈ Ico M N, min (primeGap n) H + ∑ n ∈ Ico M N, (primeGap n - H) =
      ∑ n ∈ Ico M N, (primeGap n - 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => by omega
  omega

/-- The count from the first prime: `B_N = ∑_{n<N} min (primeGap n) H`. -/
theorem nonemptyWindowStarts_eq_sum (N H : ℕ) :
    nonemptyWindowStarts N H = ∑ n ∈ range N, min (primeGap n) H := by
  rw [nonemptyWindowStarts, card_nonemptyWindow_fixed (Nat.zero_le N), range_eq_Ico]

/-- `N log N - log N! ≤ N`, from `N^N / N! ≤ e^N`. -/
theorem natCast_mul_log_sub_log_factorial_le (N : ℕ) :
    (N : ℝ) * log N - log (N.factorial : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hpow : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hlog := Real.log_le_log (div_pos hpow hfac) h
  rw [Real.log_exp, Real.log_div hpow.ne' hfac.ne', Real.log_pow] at hlog
  exact hlog

/-- `∑_{1 ≤ n < N} (log N - log n) ≤ N`. -/
theorem sum_log_sub_log_le (N : ℕ) :
    ∑ n ∈ Ico 1 N, (log N - log n) ≤ N := by
  have hsub : Ico 1 N ⊆ Ico 1 (N + 1) := Ico_subset_Ico_right (Nat.le_succ N)
  have hnn : ∀ n ∈ Ico 1 (N + 1), n ∉ Ico 1 N → 0 ≤ log N - log n := by
    intro n hn _
    rw [mem_Ico] at hn
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp hn.2
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn.1
    linarith [Real.log_le_log hpos this]
  refine (sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel]
  have hprod : ∑ n ∈ Ico 1 (N + 1), log (n : ℝ) = log (N.factorial : ℝ) := by
    rw [← Real.log_prod (fun n hn => by
      have := (mem_Ico.mp hn).1
      positivity), ← Nat.cast_prod, prod_Ico_id_eq_factorial]
  rw [hprod]
  exact natCast_mul_log_sub_log_factorial_le N

private theorem min_mul_sub_min_le {a t c : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : 0 ≤ c) : |min (a * t) c - min a c| ≤ c * (1 - t) := by
  have hat : a * t ≤ a := mul_le_of_le_one_right ha ht1
  rcases le_total a c with h | h
  · rw [min_eq_left (hat.trans h), min_eq_left h, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    nlinarith
  · rw [min_eq_right h]
    have hct : c * t ≤ a * t := mul_le_mul_of_nonneg_right h ht0
    rw [abs_le]
    constructor
    · have := min_le_right (a * t) c
      have : c * t ≤ min (a * t) c := le_min hct (by nlinarith)
      linarith
    · have := min_le_right (a * t) c
      nlinarith

/-- The term of index `1 ≤ n ≤ N`. -/
private theorem term_bound {N n : ℕ} (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N) {c : ℝ}
    (hc : 0 ≤ c) :
    |((min (primeGap n) ⌊c * log N⌋₊ : ℕ) : ℝ) / log N -
        min (_root_.Erdos5.normalizedGap n) c| ≤
      1 / log N + c * ((log N - log n) / log N) := by
  set L := log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hcL : 0 ≤ c * L := mul_nonneg hc hL.le
  set H := ⌊c * L⌋₊
  have hH1 : (H : ℝ) ≤ c * L := Nat.floor_le hcL
  have hH2 : c * L < H + 1 := Nat.lt_floor_add_one _
  set G : ℝ := ((primeGap n : ℕ) : ℝ)
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set ℓ := log (n : ℝ)
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by exact_mod_cast hn1)
  have hℓL : ℓ ≤ L := Real.log_le_log hn0 (by exact_mod_cast hnN)
  rw [Nat.cast_min]
  -- Replace the integer horizon `H / L` by `c`.
  have h1 : |min G H / L - min (G / L) c| ≤ 1 / L := by
    rw [← min_div_div_right hL.le]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_sub_comm,
      abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ hL]; linarith),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hL]
    linarith
  -- Replace `log N` by `log n` in the normalization.
  have h2 : |min (G / L) c - min (_root_.Erdos5.normalizedGap n) c| ≤
      c * ((L - ℓ) / L) := by
    have hgap : _root_.Erdos5.normalizedGap n = G / ℓ := rfl
    rw [hgap]
    rcases hℓ0.eq_or_lt with hℓ | hℓ
    · rw [← hℓ, div_zero, min_eq_left hc, sub_zero, sub_zero, div_self hL.ne', mul_one,
        abs_of_nonneg (le_min (div_nonneg hG hL.le) hc)]
      exact min_le_right _ _
    · have ht : G / L = G / ℓ * (ℓ / L) := by field_simp
      rw [ht, sub_div, div_self hL.ne']
      exact min_mul_sub_min_le (div_nonneg hG hℓ.le) (div_nonneg hℓ0 hL.le)
        ((div_le_one hL).mpr hℓL) hc
  calc _ ≤ |min G H / L - min (G / L) c| +
        |min (G / L) c - min (_root_.Erdos5.normalizedGap n) c| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

/-- The term of index `0`. -/
private theorem term_bound_zero {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    |((min (primeGap 0) ⌊c * log N⌋₊ : ℕ) : ℝ) / log N -
        min (_root_.Erdos5.normalizedGap 0) c| ≤ c := by
  have hL : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hgap : _root_.Erdos5.normalizedGap 0 = 0 := by
    simp [_root_.Erdos5.normalizedGap]
  rw [hgap, min_eq_left hc, sub_zero, abs_of_nonneg (by positivity), div_le_iff₀ hL]
  calc ((min (primeGap 0) ⌊c * log N⌋₊ : ℕ) : ℝ) ≤ (⌊c * log N⌋₊ : ℝ) :=
        Nat.cast_le.mpr (min_le_right _ _)
    _ ≤ c * log N := Nat.floor_le (mul_nonneg hc hL.le)

/-- The explicit error bound: for `N ≥ 2`,
`|B_N(c) / (N log N) - (∑_{n<N} min gₙ c) / N| ≤ c / N + (1 + c) / log N`. -/
theorem abs_nonemptyWindowStarts_sub_le {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    |(nonemptyWindowStarts N ⌊c * log N⌋₊ : ℝ) / (N * log N) -
        (∑ n ∈ range N, min (_root_.Erdos5.normalizedGap n) c) / N| ≤
      c / N + (1 + c) / log N := by
  set L := log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set a : ℕ → ℝ := fun n => ((min (primeGap n) ⌊c * L⌋₊ : ℕ) : ℝ) / L
  set b : ℕ → ℝ := fun n => min (_root_.Erdos5.normalizedGap n) c
  have hB : (nonemptyWindowStarts N ⌊c * L⌋₊ : ℝ) / (N * L) = (∑ n ∈ range N, a n) / N := by
    rw [nonemptyWindowStarts_eq_sum, Nat.cast_sum, ← sum_div, div_div, mul_comm L]
  rw [hB, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hsplit : range N = insert 0 (Ico 1 N) := by
    rw [range_eq_Ico]
    exact (insert_Ico_add_one_left_eq_Ico (a := 0) (by omega)).symm
  rw [hsplit, sum_insert (by simp)]
  refine (abs_add_le _ _).trans ?_
  have h0 : |a 0 - b 0| ≤ c := term_bound_zero hN hc
  have hrest : |∑ n ∈ Ico 1 N, (a n - b n)| ≤
      ∑ n ∈ Ico 1 N, (1 / L + c * ((L - log n) / L)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => by
      rw [mem_Ico] at hn
      exact term_bound hN hn.1 hn.2.le hc)
  have hcount : ∑ n ∈ Ico 1 N, (1 / L + c * ((L - log n) / L)) ≤ N / L + c * (N / L) := by
    rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum, ← sum_div]
    gcongr
    · rw [Nat.cast_sub (by omega), mul_one_div]
      gcongr
      linarith
    · exact sum_log_sub_log_le N
  have hfinal : c + (N / L + c * (N / L)) ≤ (c / N + (1 + c) / L) * N := by
    rw [add_mul, div_mul_cancel₀ _ hNpos.ne']
    have : (1 + c) / L * N = N / L + c * (N / L) := by ring
    linarith
  linarith

/-- **Truncated normalized gap moments from nonempty windows.** For every `c ≥ 0`,
`B_N(c) / (N log N) - (∑_{n<N} min gₙ c) / N → 0`, unconditionally. -/
theorem tendsto_nonemptyWindowStarts_sub_truncatedGapMean {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ => (nonemptyWindowStarts N ⌊c * log N⌋₊ : ℝ) / (N * log N) -
        (∑ n ∈ range N, min (_root_.Erdos5.normalizedGap n) c) / N) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun N : ℕ => c / N + (1 + c) / log (N : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).add
      (hlog.const_div_atTop (1 + c))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Real.norm_eq_abs]
  exact abs_nonemptyWindowStarts_sub_le hN hc

/-- The truncation `t ↦ min (max t 0) c` as a bounded continuous real function. -/
noncomputable def truncAt (c : ℝ) (hc : 0 ≤ c) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => min (max t 0) c, by fun_prop⟩ c (by
      intro x y
      simp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;>
      · simp only [max_def, min_def]
        split_ifs <;> linarith)

theorem truncAt_apply (c : ℝ) (hc : 0 ≤ c) (t : ℝ) : truncAt c hc t = min (max t 0) c := rfl

/-- Integrals against an empirical law average over its `N + 1` indices. -/
theorem integral_empiricalGapLaw (N : ℕ) (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ t, f t ∂(empiricalGapLaw N : Measure ℝ) =
      (∑ n ∈ range (N + 1), f (_root_.Erdos5.normalizedGap n)) / (N + 1) := by
  have hm : Measurable _root_.Erdos5.normalizedGap := measurable_of_countable _
  change ∫ t, f t ∂((PMF.uniformOfFinset (range (N + 1))
    (by simp)).map _root_.Erdos5.normalizedGap).toMeasure = _
  rw [← PMF.toMeasure_map _ _ hm, integral_map hm.aemeasurable
    f.continuous.aestronglyMeasurable]
  rw [PMF.integral_eq_tsum _ _ (Integrable.of_bound
      (measurable_of_countable _).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun n => f.norm_coe_le_norm _))]
  rw [tsum_eq_sum (s := range (N + 1)) (fun n hn => by
    simp [PMF.uniformOfFinset_apply, hn])]
  rw [sum_div]
  refine sum_congr rfl fun n hn => ?_
  simp only [PMF.uniformOfFinset_apply, hn, if_true, card_range, smul_eq_mul]
  rw [ENNReal.toReal_inv, ← Nat.cast_add_one, ENNReal.toReal_natCast, Nat.cast_add_one,
    div_eq_inv_mul]

/-- **Weak limits.** Along a sequence `φ j → ∞` with `empiricalGapLaw (φ j) → μ` weakly,
`B_{φ j + 1}(c) / ((φ j + 1) log (φ j + 1)) → ∫ min (max t 0) c dμ`. -/
theorem tendsto_nonemptyWindowStarts_of_tendsto_empiricalGapLaw {c : ℝ} (hc : 0 ≤ c)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun j => empiricalGapLaw (φ j)) atTop (𝓝 μ)) :
    Tendsto (fun j => (nonemptyWindowStarts (φ j + 1) ⌊c * log ((φ j + 1 : ℕ) : ℝ)⌋₊ : ℝ) /
        (((φ j + 1 : ℕ) : ℝ) * log ((φ j + 1 : ℕ) : ℝ))) atTop
      (𝓝 (∫ t, min (max t 0) c ∂(μ : Measure ℝ))) := by
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (truncAt c hc)
  simp only [truncAt_apply] at hint
  have hmean : ∀ N : ℕ, ∫ t, min (max t 0) c ∂(empiricalGapLaw N : Measure ℝ) =
      (∑ n ∈ range (N + 1), min (_root_.Erdos5.normalizedGap n) c) / ((N + 1 : ℕ) : ℝ) := by
    intro N
    have := integral_empiricalGapLaw N (truncAt c hc)
    simp only [truncAt_apply] at this
    rw [this, Nat.cast_add_one]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [max_eq_left (_root_.Erdos5.normalizedGap_nonneg n)]
  simp only [hmean] at hint
  have hdiff := (tendsto_nonemptyWindowStarts_sub_truncatedGapMean hc).comp
    ((tendsto_add_atTop_nat 1).comp hφ)
  have := hdiff.add hint
  rw [zero_add] at this
  refine this.congr fun j => ?_
  simp only [Function.comp_apply]
  ring

end ErdosSwarm.Erdos5
