import ErdosSwarm.Erdos5MinTestWeakLaw
import ErdosSwarm.Erdos5NonemptyWindowGapMoment
import ErdosSwarm.Erdos5CappedWindows

/-!
# The weak law of `k`-prime spacings from capped span sums

Write `S(n,k) = p_{n+k} - p_n` and let `ν_N` be the law of `S(n,k) / log n` at a uniformly
sampled index `n ∈ {0, …, N}` (Lean's real division gives `0` at `n = 0, 1`). With
`L = log N` and `H = ⌊c L⌋₊`,
`|∑_{n<N} min H S(n,k) / (N L) - (∑_{n<N} min c (S(n,k) / log n)) / N| ≤ c / N + (1 + c) / L`,
by the estimate `|min c (a t) - min c a| ≤ c (1 - t)` with `t = log n / L`.

The integral of the capped test `min c x₊` against `ν_N` is exactly the mean on the right (with
`N + 1` indices), so the characterization `tendsto_iff_forall_minTest_tendsto` turns weak
convergence of `ν_{φ i}` into convergence of the capped span sums at `φ i + 1` for every `c ≥ 0`.
The accepted endpoint bound `cappedPrimeWindowCount_dist_le` puts the capped sliding-window
count `W_k(0, N, H) = ∑_{p_0 ≤ x < p_N} min k (primesInWindow x H)` within `(k - 1) H` of the
capped span sum, which gives the same characterization for the window counts
(`tendsto_empiricalKSpanLaw_iff_cappedPrimeWindowCount`).
No prime number theorem or independence hypothesis is used.
-/

open Finset Filter Real MeasureTheory Topology

namespace ErdosSwarm.Erdos5

/-- The span `S(n,k) = primeSpacing n k = p_{n+k} - p_n`, normalized by `log n` as in
`normalizedGap`. -/
noncomputable def normalizedKSpan (n k : ℕ) : ℝ := (primeSpacing n k : ℝ) / log n

theorem normalizedKSpan_nonneg (n k : ℕ) : 0 ≤ normalizedKSpan n k :=
  div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)

/-- One gap is the upstream prime gap. -/
theorem primeSpacing_one (n : ℕ) : primeSpacing n 1 = primeGap n := rfl

/-- With `k = 1` the normalized span is the upstream `normalizedGap`. -/
theorem normalizedKSpan_one (n : ℕ) : normalizedKSpan n 1 = _root_.Erdos5.normalizedGap n := rfl

theorem primeSpacing_zero (n : ℕ) : primeSpacing n 0 = 0 := by simp [primeSpacing]

/-- The law of `S(n,k) / log n` at a uniformly sampled index in `{0, …, N}`. -/
noncomputable def empiricalKSpanLaw (k N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((PMF.uniformOfFinset (range (N + 1)) (by simp)).map fun n => normalizedKSpan n k).toMeasure,
    inferInstance⟩

/-- No empirical law charges the negative half-line. -/
theorem empiricalKSpanLaw_Iio_zero (k N : ℕ) :
    (empiricalKSpanLaw k N : Measure ℝ) (Set.Iio 0) = 0 := by
  change ((PMF.uniformOfFinset (range (N + 1)) (by simp)).map
    fun n => normalizedKSpan n k).toMeasure (Set.Iio 0) = 0
  rw [PMF.toMeasure_apply_eq_zero_iff _ measurableSet_Iio, PMF.support_map, Set.disjoint_left]
  rintro _ ⟨n, -, rfl⟩ h
  exact (not_lt.mpr (normalizedKSpan_nonneg n k)) h

/-- Integrals against the empirical law average over its `N + 1` indices. -/
theorem integral_empiricalKSpanLaw (k N : ℕ) (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, f x ∂(empiricalKSpanLaw k N : Measure ℝ) =
      (∑ n ∈ range (N + 1), f (normalizedKSpan n k)) / (N + 1) := by
  set g : ℕ → ℝ := fun n => normalizedKSpan n k
  have hm : Measurable g := measurable_of_countable _
  change ∫ x, f x ∂((PMF.uniformOfFinset (range (N + 1)) (by simp)).map g).toMeasure = _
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

/-- The capped first moment of the empirical law is the mean of `min c (S(n,k) / log n)`. -/
theorem integral_minTest_empiricalKSpanLaw (k N : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∫ x, min c (max x 0) ∂(empiricalKSpanLaw k N : Measure ℝ) =
      (∑ n ∈ range (N + 1), min c (normalizedKSpan n k)) / ((N + 1 : ℕ) : ℝ) := by
  have := integral_empiricalKSpanLaw k N (minTest c hc)
  simp only [minTest_apply] at this
  rw [this, Nat.cast_add_one]
  congr 1
  exact sum_congr rfl fun n _ => by rw [max_eq_left (normalizedKSpan_nonneg n k)]

/-- Rescaling by `t ∈ [0, 1]` moves `min c a` by at most `c (1 - t)`. -/
theorem abs_min_mul_sub_min_le {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : |min c (a * t) - min c a| ≤ c * (1 - t) := by
  have hat : a * t ≤ a := by nlinarith
  have hle : min c (a * t) ≤ min c a := min_le_min_left c hat
  rw [abs_of_nonpos (by linarith), neg_sub]
  rcases le_total a c with hac | hca
  · rw [min_eq_right hac, min_eq_right (hat.trans hac)]
    nlinarith
  · rw [min_eq_left hca]
    have : c * t ≤ min c (a * t) := le_min (by nlinarith) (by nlinarith)
    linarith

/-- The term of index `n ≤ N`. -/
private theorem kSpan_term_bound {N n : ℕ} (hN : 2 ≤ N) (hnN : n ≤ N) {c : ℝ} (hc : 0 ≤ c)
    (k : ℕ) :
    |((min ⌊c * log N⌋₊ (primeSpacing n k) : ℕ) : ℝ) / log N - min c (normalizedKSpan n k)| ≤
      1 / log N + c * ((log N - log n) / log N) := by
  set L := log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hcL : 0 ≤ c * L := mul_nonneg hc hL.le
  set H := ⌊c * L⌋₊
  have hH1 : (H : ℝ) ≤ c * L := Nat.floor_le hcL
  have hH2 : c * L < H + 1 := Nat.lt_floor_add_one _
  set S : ℝ := ((primeSpacing n k : ℕ) : ℝ)
  have hS : 0 ≤ S := Nat.cast_nonneg _
  set ℓ := log (n : ℝ)
  have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg n
  have hℓL : ℓ ≤ L := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ℓ, Nat.cast_zero, Real.log_zero]
      exact hL.le
    · exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hnN)
  rw [Nat.cast_min]
  -- Replace the integer horizon `H` by `c log N`.
  have h1 : |min (H : ℝ) S / L - min c (S / L)| ≤ 1 / L := by
    have hHc : |(H : ℝ) / L - c| ≤ 1 / L := by
      have heq : (H : ℝ) / L - c = ((H : ℝ) - c * L) / L := by field_simp
      rw [heq, abs_div, abs_of_pos hL]
      refine div_le_div_of_nonneg_right ?_ hL.le
      rw [abs_le]
      constructor <;> linarith
    rw [← min_div_div_right hL.le]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact hHc
  -- Replace `log N` by `log n` in the normalization.
  have h2 : |min c (S / L) - min c (normalizedKSpan n k)| ≤ c * ((L - ℓ) / L) := by
    have hspan : normalizedKSpan n k = S / ℓ := rfl
    rw [hspan]
    rcases hℓ0.eq_or_lt with hℓ | hℓ
    · rw [← hℓ, div_zero, min_eq_right hc, sub_zero, sub_zero, div_self hL.ne', mul_one,
        abs_of_nonneg (le_min hc (div_nonneg hS hL.le))]
      exact min_le_left _ _
    · have hS' : S / L = S / ℓ * (ℓ / L) := by field_simp
      rw [hS', sub_div, div_self hL.ne']
      exact abs_min_mul_sub_min_le (div_nonneg hS hℓ.le) hc (div_nonneg hℓ0 hL.le)
        ((div_le_one hL).mpr hℓL)
  calc _ ≤ |min (H : ℝ) S / L - min c (S / L)| + |min c (S / L) - min c (normalizedKSpan n k)| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

/-- **Explicit error bound.** For `N ≥ 2`, `c ≥ 0` and every `k`, with `H = ⌊c log N⌋₊`,
`|∑_{n<N} min H S(n,k) / (N log N) - (∑_{n<N} min c (S(n,k) / log n)) / N| ≤
c / N + (1 + c) / log N`. -/
theorem abs_kSpanSum_sub_le {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    |((∑ n ∈ range N, min ⌊c * log N⌋₊ (primeSpacing n k) : ℕ) : ℝ) / (N * log N) -
        (∑ n ∈ range N, min c (normalizedKSpan n k)) / N| ≤
      c / N + (1 + c) / log N := by
  set L := log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set a : ℕ → ℝ := fun n => ((min ⌊c * L⌋₊ (primeSpacing n k) : ℕ) : ℝ) / L
  set b : ℕ → ℝ := fun n => min c (normalizedKSpan n k)
  have hA : ((∑ n ∈ range N, min ⌊c * L⌋₊ (primeSpacing n k) : ℕ) : ℝ) / (N * L) =
      (∑ n ∈ range N, a n) / N := by
    rw [Nat.cast_sum, ← sum_div, div_div, mul_comm L]
  rw [hA, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hterms : |∑ n ∈ range N, (a n - b n)| ≤
      ∑ n ∈ range N, (1 / L + c * ((L - log n) / L)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn =>
      kSpan_term_bound hN (mem_range.mp hn).le hc k)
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

/-- The capped span sums and the capped normalized means agree asymptotically. -/
theorem tendsto_kSpanSum_sub_mean {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    Tendsto (fun N : ℕ =>
        ((∑ n ∈ range N, min ⌊c * log N⌋₊ (primeSpacing n k) : ℕ) : ℝ) / (N * log N) -
          (∑ n ∈ range N, min c (normalizedKSpan n k)) / N) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun N : ℕ => c / N + (1 + c) / log (N : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).add
      (hlog.const_div_atTop (1 + c))
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [Real.norm_eq_abs]
  exact abs_kSpanSum_sub_le hN hc k

/-- **Weak law from capped span sums.** Along `φ i → ∞` and for a probability law `μ` on
`[0, ∞)`, the empirical laws of `S(n,k) / log n` converge weakly to `μ` iff for every `c ≥ 0`
the capped span sums `∑_{n ≤ φ i} min ⌊c log (φ i + 1)⌋₊ S(n,k)`, divided by
`(φ i + 1) log (φ i + 1)`, tend to `∫ min c t₊ dμ`. -/
theorem tendsto_empiricalKSpanLaw_iff_kSpanSum (k : ℕ) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure ℝ}
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun i => empiricalKSpanLaw k (φ i)) atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i =>
          ((∑ n ∈ range (φ i + 1), min ⌊c * log ((φ i + 1 : ℕ) : ℝ)⌋₊ (primeSpacing n k) : ℕ) : ℝ) /
            (((φ i + 1 : ℕ) : ℝ) * log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (∫ t, min c (max t 0) ∂(μ : Measure ℝ))) := by
  rw [tendsto_iff_forall_minTest_tendsto (fun i => empiricalKSpanLaw_Iio_zero k (φ i)) hμ0]
  refine forall₂_congr fun c hc => ?_
  simp only [integral_minTest_empiricalKSpanLaw k _ c hc]
  have hdiff := (tendsto_kSpanSum_sub_mean hc k).comp ((tendsto_add_atTop_nat 1).comp hφ)
  constructor
  · intro h
    have := hdiff.add h
    rw [zero_add] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]
    ring
  · intro h
    have := h.sub hdiff
    rw [sub_zero] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]
    ring

/-- Any count within `B · H` of the capped span sum at horizon `H` has the same normalized
limits; the finite endpoint identity for capped sliding windows gives such a bound with
`B = k - 1`. -/
theorem tendsto_empiricalKSpanLaw_iff_of_abs_sub_le (k : ℕ) {W : ℕ → ℕ → ℕ} {B : ℝ}
    (hW : ∀ N H, |(W N H : ℝ) - ((∑ n ∈ range N, min H (primeSpacing n k) : ℕ) : ℝ)| ≤ B * H)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure ℝ}
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun i => empiricalKSpanLaw k (φ i)) atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i => (W (φ i + 1) ⌊c * log ((φ i + 1 : ℕ) : ℝ)⌋₊ : ℝ) /
            (((φ i + 1 : ℕ) : ℝ) * log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (∫ t, min c (max t 0) ∂(μ : Measure ℝ))) := by
  rw [tendsto_empiricalKSpanLaw_iff_kSpanSum k hφ hμ0]
  refine forall₂_congr fun c hc => ?_
  have hd : Tendsto (fun N : ℕ => (W N ⌊c * log N⌋₊ : ℝ) / (N * log N) -
      ((∑ n ∈ range N, min ⌊c * log N⌋₊ (primeSpacing n k) : ℕ) : ℝ) / (N * log N)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (|B| * c))
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hL : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hNL : 0 < (N : ℝ) * log N := mul_pos hNpos hL
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hNL, div_le_div_iff₀ hNL hNpos]
    have hH : (⌊c * log N⌋₊ : ℝ) ≤ c * log N := Nat.floor_le (mul_nonneg hc hL.le)
    have h3 : B * (⌊c * log N⌋₊ : ℝ) ≤ |B| * (c * log N) :=
      (mul_le_mul_of_nonneg_right (le_abs_self B) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hH (abs_nonneg B))
    calc _ ≤ (|B| * (c * log N)) * N :=
          mul_le_mul_of_nonneg_right ((hW N _).trans h3) hNpos.le
      _ = |B| * c * (N * log N) := by ring
  have hd' := hd.comp ((tendsto_add_atTop_nat 1).comp hφ)
  constructor
  · intro h
    have := hd'.add h
    rw [zero_add] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]
    ring
  · intro h
    have := h.sub hd'
    rw [sub_zero] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]
    ring

/-- `|a - b| ≤ Nat.dist a b` after casting to `ℝ`. -/
private theorem abs_natCast_sub_le_dist (a b : ℕ) : |(a : ℝ) - b| ≤ (Nat.dist a b : ℝ) := by
  unfold Nat.dist
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

/-- **Weak law from capped window counts.** For every `k`, along `φ i → ∞` and for a
probability law `μ` on `[0, ∞)`, the empirical laws of `S(n,k) / log n` converge weakly to `μ`
iff for every `c ≥ 0` the capped sliding-window count
`W_k(0, φ i + 1, H) = ∑_{p_0 ≤ x < p_{φ i + 1}} min k (primesInWindow x H)` with
`H = ⌊c log (φ i + 1)⌋₊`, divided by `(φ i + 1) log (φ i + 1)`, tends to `∫ min c t₊ dμ`.
The accepted endpoint bound `cappedPrimeWindowCount_dist_le` costs at most `(k - 1) H`. -/
theorem tendsto_empiricalKSpanLaw_iff_cappedPrimeWindowCount (k : ℕ) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure ℝ}
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) :
    Tendsto (fun i => empiricalKSpanLaw k (φ i)) atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun i =>
          (cappedPrimeWindowCount 0 (φ i + 1) ⌊c * log ((φ i + 1 : ℕ) : ℝ)⌋₊ k : ℝ) /
            (((φ i + 1 : ℕ) : ℝ) * log ((φ i + 1 : ℕ) : ℝ))) atTop
        (𝓝 (∫ t, min c (max t 0) ∂(μ : Measure ℝ))) := by
  refine tendsto_empiricalKSpanLaw_iff_of_abs_sub_le k
    (W := fun N H => cappedPrimeWindowCount 0 N H k) (B := ((k - 1 : ℕ) : ℝ)) (fun N H => ?_) hφ hμ0
  have h := cappedPrimeWindowCount_dist_le (Nat.zero_le N) H k
  rw [← range_eq_Ico] at h
  refine (abs_natCast_sub_le_dist _ _).trans ?_
  exact_mod_cast h

end ErdosSwarm.Erdos5
