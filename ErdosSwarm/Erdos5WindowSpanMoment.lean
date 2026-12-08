import ErdosSwarm.Erdos5NonemptyWindowGapMoment
import ErdosSwarm.Erdos5WindowGapCount

/-!
# Windows with at least `j+1` primes and the joint law of gap and span

For a start `x ∈ [pₙ, pₙ₊₁)` the window `(x, x+H]` contains at least `j+1` primes exactly when
it reaches `pₙ₊₁₊ⱼ`, so the accepted finite count `primeWindowStartCount_eq_sum` gives
`A_N(H) = ∑_{n<N} min gₙ (H - sₙ,ⱼ)` with `sₙ,ⱼ = pₙ₊₁₊ⱼ - pₙ₊₁`. With `H = ⌊c log N⌋₊` we
compare `A_N / (N log N)` with the mean of `min ĝₙ (c - ŝₙ,ⱼ)₊`, where `ĝₙ` and `ŝₙ,ⱼ` are the gap
and the span normalized by `log n`. The error is at most `c / N + (1 + c) / log N`, the same as for
`j = 0`. The key estimate is `|min (a t) (c - b t)₊ - min a (c - b)₊| ≤ c (1 - t)` for
`a, b, c ≥ 0` and `t ∈ [0, 1]`, used with `t = log n / log N`.

Consequently, along any subsequence on which the empirical joint law of `(ĝₙ, ŝₙ,ⱼ)` converges
weakly to `μ`, the density of starts with at least `j+1` primes in `(x, x + c log N]` converges
to `∫ min p₁₊ (c - p₂)₊ dμ`. The proof uses the bounded test function `min p₁₊ (c - p₂₊)₊`;
the portmanteau theorem shows that `μ` does not charge `{p₂ < 0}`, so the two integrals agree.
-/

open Finset Filter Real MeasureTheory Topology

namespace ErdosSwarm.Erdos5

/-- The span from `pₙ₊₁` to `pₙ₊₁₊ⱼ`, normalized by `log n` as in `normalizedGap`. -/
noncomputable def normalizedSpan (n j : ℕ) : ℝ := (followingPrimeSpan n j : ℝ) / log n

theorem normalizedSpan_nonneg (n j : ℕ) : 0 ≤ normalizedSpan n j :=
  div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)

/-- With `j = 0` the span is empty. -/
theorem normalizedSpan_zero (n : ℕ) : normalizedSpan n 0 = 0 := by
  simp [normalizedSpan, followingPrimeSpan]

/-- Rescaling both arguments by `t ∈ [0, 1]` moves `min a (c - b)₊` by at most `c (1 - t)`. -/
theorem abs_min_scale_sub_le {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |min (a * t) (max (c - b * t) 0) - min a (max (c - b) 0)| ≤ c * (1 - t) := by
  have h1t : 0 ≤ 1 - t := by linarith
  rcases le_total c b with hcb | hbc
  · rw [max_eq_right (by linarith : c - b ≤ 0), min_eq_right ha, sub_zero]
    have hnn : 0 ≤ min (a * t) (max (c - b * t) 0) :=
      le_min (mul_nonneg ha ht0) (le_max_right _ _)
    rw [abs_of_nonneg hnn]
    refine (min_le_right _ _).trans (max_le ?_ (mul_nonneg hc h1t))
    nlinarith
  · have hbt : b * t ≤ c := by nlinarith
    rw [max_eq_left (by linarith : 0 ≤ c - b), max_eq_left (by linarith : 0 ≤ c - b * t),
      abs_le]
    constructor
    · rcases le_total a c with hac | hca
      · have hle : min a (c - b) - c * (1 - t) ≤ min (a * t) (c - b * t) := by
          refine le_min ?_ ?_
          · have := min_le_left a (c - b)
            nlinarith
          · have := min_le_right a (c - b)
            nlinarith
        linarith
      · rw [min_eq_right (by linarith : c - b ≤ a)]
        have hle : c * t - b ≤ min (a * t) (c - b * t) :=
          le_min (by nlinarith) (by nlinarith)
        linarith
    · have hle : min (a * t) (c - b * t) ≤ min a (c - b) + c * (1 - t) := by
        rcases le_total a (c - b) with h | h
        · rw [min_eq_left h]
          have := min_le_left (a * t) (c - b * t)
          nlinarith
        · rw [min_eq_right h]
          have := min_le_right (a * t) (c - b * t)
          nlinarith
      linarith

/-- The real cast of a truncated natural difference. -/
private theorem natCast_tsub_eq_max (H S : ℕ) : ((H - S : ℕ) : ℝ) = max ((H : ℝ) - S) 0 := by
  rcases le_total S H with h | h
  · rw [Nat.cast_sub h, max_eq_left (by rw [sub_nonneg]; exact_mod_cast h)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_right (by rw [sub_nonpos]; exact_mod_cast h)]

/-- The term of index `n ≤ N`. -/
private theorem term_bound {N n : ℕ} (hN : 2 ≤ N) (hnN : n ≤ N) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    |((min (primeGap n) (⌊c * log N⌋₊ - followingPrimeSpan n j) : ℕ) : ℝ) / log N -
        min (_root_.Erdos5.normalizedGap n) (max (c - normalizedSpan n j) 0)| ≤
      1 / log N + c * ((log N - log n) / log N) := by
  set L := log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hcL : 0 ≤ c * L := mul_nonneg hc hL.le
  set H := ⌊c * L⌋₊
  have hH1 : (H : ℝ) ≤ c * L := Nat.floor_le hcL
  have hH2 : c * L < H + 1 := Nat.lt_floor_add_one _
  set G : ℝ := ((primeGap n : ℕ) : ℝ)
  have hG : 0 ≤ G := Nat.cast_nonneg _
  set S : ℝ := ((followingPrimeSpan n j : ℕ) : ℝ)
  have hS : 0 ≤ S := Nat.cast_nonneg _
  set ℓ := log (n : ℝ)
  have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg n
  have hℓL : ℓ ≤ L := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ℓ, Nat.cast_zero, Real.log_zero]
      exact hL.le
    · exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnN)
  rw [Nat.cast_min, natCast_tsub_eq_max]
  -- Replace the integer horizon `H` by `c log N`.
  have h1 : |min G (max ((H : ℝ) - S) 0) / L - min (G / L) (max (c - S / L) 0)| ≤ 1 / L := by
    have hm : max (c - S / L) 0 = max (c * L - S) 0 / L := by
      rw [← max_div_div_right hL.le, zero_div, sub_div, mul_div_assoc, div_self hL.ne', mul_one]
    rw [hm, min_div_div_right hL.le, ← sub_div, abs_div, abs_of_pos hL]
    refine div_le_div_of_nonneg_right ?_ hL.le
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [abs_le]
    constructor <;> linarith
  -- Replace `log N` by `log n` in the normalization.
  have h2 : |min (G / L) (max (c - S / L) 0) -
      min (_root_.Erdos5.normalizedGap n) (max (c - normalizedSpan n j) 0)| ≤
      c * ((L - ℓ) / L) := by
    have hgap : _root_.Erdos5.normalizedGap n = G / ℓ := rfl
    have hspan : normalizedSpan n j = S / ℓ := rfl
    rw [hgap, hspan]
    rcases hℓ0.eq_or_lt with hℓ | hℓ
    · rw [← hℓ, div_zero, div_zero, sub_zero, max_eq_left hc, min_eq_left hc, sub_zero,
        sub_zero, div_self hL.ne', mul_one]
      have hnn : 0 ≤ min (G / L) (max (c - S / L) 0) :=
        le_min (div_nonneg hG hL.le) (le_max_right _ _)
      rw [abs_of_nonneg hnn]
      refine (min_le_right _ _).trans (max_le ?_ hc)
      have : 0 ≤ S / L := div_nonneg hS hL.le
      linarith
    · have hG' : G / L = G / ℓ * (ℓ / L) := by field_simp
      have hS' : S / L = S / ℓ * (ℓ / L) := by field_simp
      rw [hG', hS', sub_div, div_self hL.ne']
      exact abs_min_scale_sub_le (div_nonneg hG hℓ.le) (div_nonneg hS hℓ.le) hc
        (div_nonneg hℓ0 hL.le) ((div_le_one hL).mpr hℓL)
  calc _ ≤ |min G (max ((H : ℝ) - S) 0) / L - min (G / L) (max (c - S / L) 0)| +
        |min (G / L) (max (c - S / L) 0) -
          min (_root_.Erdos5.normalizedGap n) (max (c - normalizedSpan n j) 0)| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

/-- **Explicit error bound.** For `N ≥ 2`, `c ≥ 0` and every `j`, with
`A_N = #{x ∈ [p₀, p_N) : j+1 ≤ primesInWindow x ⌊c log N⌋₊}`,
`|A_N / (N log N) - (∑_{n<N} min ĝₙ (c - ŝₙ,ⱼ)₊) / N| ≤ c / N + (1 + c) / log N`. -/
theorem abs_primeWindowStartCount_sub_le {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    |(primeWindowStartCount 0 N ⌊c * log N⌋₊ (j + 1) : ℝ) / (N * log N) -
        (∑ n ∈ range N, min (_root_.Erdos5.normalizedGap n)
          (max (c - normalizedSpan n j) 0)) / N| ≤
      c / N + (1 + c) / log N := by
  set L := log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set a : ℕ → ℝ := fun n =>
    ((min (primeGap n) (⌊c * L⌋₊ - followingPrimeSpan n j) : ℕ) : ℝ) / L
  set b : ℕ → ℝ := fun n =>
    min (_root_.Erdos5.normalizedGap n) (max (c - normalizedSpan n j) 0)
  have hA : (primeWindowStartCount 0 N ⌊c * L⌋₊ (j + 1) : ℝ) / (N * L) =
      (∑ n ∈ range N, a n) / N := by
    rw [primeWindowStartCount_eq_sum (Nat.zero_le N), ← range_eq_Ico, Nat.cast_sum, ← sum_div,
      div_div, mul_comm L]
  rw [hA, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hterms : |∑ n ∈ range N, (a n - b n)| ≤
      ∑ n ∈ range N, (1 / L + c * ((L - log n) / L)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn =>
      term_bound hN (mem_range.mp hn).le hc j)
  have hsplit : range N = insert 0 (Ico 1 N) := by
    rw [range_eq_Ico]
    exact (insert_Ico_add_one_left_eq_Ico (a := 0) (by omega)).symm
  have hlogsum : ∑ n ∈ range N, (L - log n) ≤ L + N := by
    rw [hsplit, sum_insert (by simp), Nat.cast_zero, Real.log_zero, sub_zero]
    linarith [sum_log_sub_log_le N]
  have hcount : ∑ n ∈ range N, (1 / L + c * ((L - log n) / L)) ≤
      N / L + c * ((L + N) / L) := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_div, mul_one_div]
    gcongr
  have hfinal : N / L + c * ((L + N) / L) = (c / N + (1 + c) / L) * N := by
    field_simp
    ring
  linarith

/-- **Windows with at least `j+1` primes.** For every `c ≥ 0` and `j`,
`A_N / (N log N) - (∑_{n<N} min ĝₙ (c - ŝₙ,ⱼ)₊) / N → 0`, unconditionally. -/
theorem tendsto_primeWindowStartCount_sub_gapSpanMean {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    Tendsto (fun N : ℕ => (primeWindowStartCount 0 N ⌊c * log N⌋₊ (j + 1) : ℝ) / (N * log N) -
        (∑ n ∈ range N, min (_root_.Erdos5.normalizedGap n)
          (max (c - normalizedSpan n j) 0)) / N) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun N : ℕ => c / N + (1 + c) / log (N : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).add
      (hlog.const_div_atTop (1 + c))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Real.norm_eq_abs]
  exact abs_primeWindowStartCount_sub_le hN hc j

/-- The law of `(ĝₙ, ŝₙ,ⱼ)` at a uniformly sampled index in `{0, …, N}`, indexed like
`empiricalGapLaw`. -/
noncomputable def empiricalGapSpanLaw (j N : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨((PMF.uniformOfFinset (range (N + 1)) (by simp)).map
    fun n => (_root_.Erdos5.normalizedGap n, normalizedSpan n j)).toMeasure, inferInstance⟩

/-- The test function `p ↦ min p₁₊ (c - p₂₊)₊`, bounded by `c`. -/
noncomputable def gapSpanTest (c : ℝ) (hc : 0 ≤ c) : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p => min (max p.1 0) (max (c - max p.2 0) 0), by fun_prop⟩ c (by
      intro p q
      simp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;>
      · simp only [max_def, min_def]
        split_ifs <;> linarith)

theorem gapSpanTest_apply (c : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    gapSpanTest c hc p = min (max p.1 0) (max (c - max p.2 0) 0) := rfl

/-- Integrals against the empirical joint law average over its `N + 1` indices. -/
theorem integral_empiricalGapSpanLaw (j N : ℕ) (f : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    ∫ p, f p ∂(empiricalGapSpanLaw j N : Measure (ℝ × ℝ)) =
      (∑ n ∈ range (N + 1), f (_root_.Erdos5.normalizedGap n, normalizedSpan n j)) / (N + 1) := by
  set g : ℕ → ℝ × ℝ := fun n => (_root_.Erdos5.normalizedGap n, normalizedSpan n j)
  have hm : Measurable g := measurable_of_countable _
  change ∫ p, f p ∂((PMF.uniformOfFinset (range (N + 1)) (by simp)).map g).toMeasure = _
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

/-- Weak limits of the joint law, with the bounded continuous test function
`min p₁₊ (c - p₂₊)₊`: along `φ i → ∞` with `empiricalGapSpanLaw j (φ i) → μ` weakly,
`A_{φ i + 1} / ((φ i + 1) log (φ i + 1)) → ∫ min p₁₊ (c - p₂₊)₊ dμ`. -/
theorem tendsto_primeWindowStartCount_of_tendsto_empiricalGapSpanLaw_clamp {c : ℝ} (hc : 0 ≤ c)
    (j : ℕ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure (ℝ × ℝ)}
    (hμ : Tendsto (fun i => empiricalGapSpanLaw j (φ i)) atTop (𝓝 μ)) :
    Tendsto (fun i =>
        (primeWindowStartCount 0 (φ i + 1) ⌊c * log ((φ i + 1 : ℕ) : ℝ)⌋₊ (j + 1) : ℝ) /
          (((φ i + 1 : ℕ) : ℝ) * log ((φ i + 1 : ℕ) : ℝ))) atTop
      (𝓝 (∫ p, min (max p.1 0) (max (c - max p.2 0) 0) ∂(μ : Measure (ℝ × ℝ)))) := by
  have hint :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (gapSpanTest c hc)
  simp only [gapSpanTest_apply] at hint
  have hmean : ∀ N : ℕ,
      ∫ p, min (max p.1 0) (max (c - max p.2 0) 0) ∂(empiricalGapSpanLaw j N : Measure (ℝ × ℝ)) =
        (∑ n ∈ range (N + 1), min (_root_.Erdos5.normalizedGap n)
          (max (c - normalizedSpan n j) 0)) / ((N + 1 : ℕ) : ℝ) := by
    intro N
    have := integral_empiricalGapSpanLaw j N (gapSpanTest c hc)
    simp only [gapSpanTest_apply] at this
    rw [this, Nat.cast_add_one]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [max_eq_left (_root_.Erdos5.normalizedGap_nonneg n),
      max_eq_left (normalizedSpan_nonneg n j)]
  simp only [hmean] at hint
  have hdiff := (tendsto_primeWindowStartCount_sub_gapSpanMean hc j).comp
    ((tendsto_add_atTop_nat 1).comp hφ)
  have := hdiff.add hint
  rw [zero_add] at this
  refine this.congr fun i => ?_
  simp only [Function.comp_apply]
  ring


/-- No empirical joint law charges a negative span. -/
theorem empiricalGapSpanLaw_apply_snd_neg (j N : ℕ) :
    (empiricalGapSpanLaw j N : Measure (ℝ × ℝ)) {p | p.2 < 0} = 0 := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < 0} :=
    measurableSet_lt measurable_snd measurable_const
  change ((PMF.uniformOfFinset (range (N + 1)) (by simp)).map
    fun n => (_root_.Erdos5.normalizedGap n, normalizedSpan n j)).toMeasure {p | p.2 < 0} = 0
  rw [PMF.toMeasure_apply_eq_zero_iff _ hS, PMF.support_map, Set.disjoint_left]
  rintro _ ⟨n, -, rfl⟩ h
  exact (not_lt.mpr (normalizedSpan_nonneg n j)) h

/-- By the portmanteau theorem, a weak limit of empirical joint laws does not charge negative
spans either. -/
theorem ae_snd_nonneg_of_tendsto_empiricalGapSpanLaw (j : ℕ) {φ : ℕ → ℕ}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (hμ : Tendsto (fun i => empiricalGapSpanLaw j (φ i)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂(μ : Measure (ℝ × ℝ)), 0 ≤ p.2 := by
  rw [ae_iff]
  simp only [not_le]
  have hopen : IsOpen {p : ℝ × ℝ | p.2 < 0} := isOpen_lt continuous_snd continuous_const
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hopen
  simp only [empiricalGapSpanLaw_apply_snd_neg, liminf_const] at h
  exact nonpos_iff_eq_zero.mp h

/-- **Weak limits of the joint law.** Along `φ i → ∞` with `empiricalGapSpanLaw j (φ i) → μ`
weakly, `A_{φ i + 1} / ((φ i + 1) log (φ i + 1)) → ∫ min p₁₊ (c - p₂)₊ dμ`. The limit law does
not charge negative spans, so this is the integral of the clamped test function above. -/
theorem tendsto_primeWindowStartCount_of_tendsto_empiricalGapSpanLaw {c : ℝ} (hc : 0 ≤ c)
    (j : ℕ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure (ℝ × ℝ)}
    (hμ : Tendsto (fun i => empiricalGapSpanLaw j (φ i)) atTop (𝓝 μ)) :
    Tendsto (fun i =>
        (primeWindowStartCount 0 (φ i + 1) ⌊c * log ((φ i + 1 : ℕ) : ℝ)⌋₊ (j + 1) : ℝ) /
          (((φ i + 1 : ℕ) : ℝ) * log ((φ i + 1 : ℕ) : ℝ))) atTop
      (𝓝 (∫ p, min (max p.1 0) (max (c - p.2) 0) ∂(μ : Measure (ℝ × ℝ)))) := by
  have heq : ∫ p, min (max p.1 0) (max (c - p.2) 0) ∂(μ : Measure (ℝ × ℝ)) =
      ∫ p, min (max p.1 0) (max (c - max p.2 0) 0) ∂(μ : Measure (ℝ × ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_snd_nonneg_of_tendsto_empiricalGapSpanLaw j hμ] with p hp
    rw [max_eq_left hp]
  rw [heq]
  exact tendsto_primeWindowStartCount_of_tendsto_empiricalGapSpanLaw_clamp hc j hφ hμ

end ErdosSwarm.Erdos5
