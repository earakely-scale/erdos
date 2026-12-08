import ErdosSwarm.Erdos5KSpanWeakLaw
import ErdosSwarm.Erdos5SpacingPairs

/-!
# Erdős #5: summed weak limits of the positive-order spacing laws

For `k ≥ 1` let `μ_{k,N} = empiricalKSpanLaw k N` be the law of `(p_(n+k) - p_n) / log n` at a
uniformly sampled index `n ∈ {0, …, N}`. Suppose that along `φ i → ∞` each `μ_{j+1,φ i}`
(`j < m`) converges weakly to `ν_j`. We show `∑_{j<m} ν_j ≤ K • volume` with one `K` that does
not depend on `m` (`exists_sum_le_smul_volume`), and `∑_j ν_j ≤ K • volume` when all orders
converge (`exists_measure_sum_le_smul_volume`). No arithmetic hypothesis is assumed.

The arithmetic input is a bound for all positive orders at the common scale `log N`
(`AllOrderSpacingBound K`): eventually at most `(K (b - a) + η) (N + 1)` pairs `(n, k)` with
`n ≤ N`, `1 ≤ k ≤ m` have `a log N < p_(n+k) - p_n ≤ b log N`. It follows from the accepted
all-orders prime-pair count `exists_spacingPairCount_le` (`exists_allOrderSpacingBound`).

The proof discards the indices `n < δ N`, at cost at most `m δ N`. For the others
`log n ≥ log N + log δ`, so the local window `(a log n, b log n)` sits inside the slightly expanded
common window `((a - ε) log N, b log N]`. The open-set portmanteau bound passes the count to the
limits on open intervals, and a scaling of `le_smul_volume_of_Ioc` extends it to all Borel sets.
-/

open Filter MeasureTheory Set Finset
open scoped Classical ENNReal NNReal Topology

namespace ErdosSwarm.Erdos5

/- ### A finite measure dominated on intervals -/

/-- A finite measure on `ℝ` with `ν (a, b] ≤ K (b - a)` for all `a < b` is at most
`K • volume`. -/
theorem finiteMeasure_le_smul_volume_of_Ioc {ν : Measure ℝ} [IsFiniteMeasure ν] {K : ℝ≥0}
    (h : ∀ a b : ℝ, a < b → ν (Ioc a b) ≤ ENNReal.ofReal (K * (b - a))) :
    ν ≤ K • (volume : Measure ℝ) := by
  rcases eq_zero_or_neZero ν with rfl | hν
  · exact Measure.zero_le _
  set c : ℝ≥0 := (ν univ).toNNReal with hc
  have hcν : (c : ℝ≥0∞) = ν univ := ENNReal.coe_toNNReal (measure_ne_top ν univ)
  have hc0 : c ≠ 0 := by
    intro h0
    have : ν univ = 0 := by rw [← hcν, h0, ENNReal.coe_zero]
    exact NeZero.ne ν (Measure.measure_univ_eq_zero.mp this)
  have hcpos : (0 : ℝ) < c := by positivity
  have hprob : IsProbabilityMeasure ((c : ℝ≥0∞)⁻¹ • ν) := by
    rw [hcν]; infer_instance
  have hle : (c : ℝ≥0∞)⁻¹ • ν ≤ (K / c) • (volume : Measure ℝ) := by
    refine le_smul_volume_of_Ioc fun a b hab => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    calc (c : ℝ≥0∞)⁻¹ * ν (Ioc a b) ≤ (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal (K * (b - a)) := by
          gcongr; exact h a b hab
      _ = ENNReal.ofReal ((K / c : ℝ≥0) * (b - a)) := by
          rw [← ENNReal.coe_inv hc0, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          field_simp
  have hνeq : ν = (c : ℝ≥0∞) • ((c : ℝ≥0∞)⁻¹ • ν) := by
    rw [smul_smul, ENNReal.mul_inv_cancel (by exact_mod_cast hc0) ENNReal.coe_ne_top, one_smul]
  rw [Measure.le_iff']
  intro s
  rw [hνeq, Measure.smul_apply, smul_eq_mul, Measure.coe_nnreal_smul_apply]
  calc (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ • ν) s
      ≤ (c : ℝ≥0∞) * (((K / c) • (volume : Measure ℝ)) s) :=
        by gcongr
    _ = (K : ℝ≥0∞) * volume s := by
        rw [Measure.coe_nnreal_smul_apply, ← mul_assoc, ← ENNReal.coe_mul,
          mul_div_cancel₀ _ hc0]

/- ### Sums of liminfs -/

/-- If `x j ≤ liminf (f j)` for `j < m` and the sums `∑_{j<m} f j i` are eventually at most
`B + η` for every `η > 0`, then `∑_{j<m} x j ≤ B`. -/
theorem sum_le_of_le_liminf {ι : Type*} {L : Filter ι} [L.NeBot] {m : ℕ} {x : ℕ → ℝ≥0∞}
    {f : ℕ → ι → ℝ≥0∞} (hx : ∀ j < m, x j ≤ liminf (f j) L) (hxfin : ∀ j < m, x j ≠ ⊤)
    {B : ℝ≥0∞} (hB : ∀ η : ℝ≥0, 0 < η → ∀ᶠ i in L, ∑ j ∈ range m, f j i ≤ B + η) :
    ∑ j ∈ range m, x j ≤ B := by
  have key : ∀ ε : ℝ≥0, 0 < ε → ∑ j ∈ range m, x j ≤ B + ((m + 1 : ℝ≥0) * ε : ℝ≥0) := by
    intro ε hε
    have hj : ∀ j ∈ range m, ∀ᶠ i in L, x j ≤ f j i + ε := by
      intro j hjm
      have hjm' : j < m := Finset.mem_range.mp hjm
      by_cases h0 : x j = 0
      · exact Eventually.of_forall fun i => by simp [h0]
      have hlt : x j - ε < liminf (f j) L :=
        (ENNReal.sub_lt_self (hxfin j hjm') h0 (by exact_mod_cast hε.ne')).trans_le (hx j hjm')
      exact (eventually_lt_of_lt_liminf hlt).mono fun i hi => tsub_le_iff_right.mp hi.le
    obtain ⟨i, hi, hBi⟩ := ((eventually_all_finset _).mpr hj).and (hB ε hε) |>.exists
    calc ∑ j ∈ range m, x j ≤ ∑ j ∈ range m, (f j i + ε) := Finset.sum_le_sum hi
      _ = ∑ j ∈ range m, f j i + m * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ B + ε + m * ε := by gcongr
      _ = B + ((m + 1 : ℝ≥0) * ε : ℝ≥0) := by
          push_cast; ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hm : (0 : ℝ≥0) < m + 1 := by positivity
  have := key (ε / (m + 1)) (div_pos hε hm)
  rwa [mul_div_cancel₀ _ hm.ne'] at this

/- ### The empirical laws of the positive-order spacings -/

/-- The mass of a measurable set counts indices. -/
theorem empiricalKSpanLaw_apply (k N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (empiricalKSpanLaw k N : Measure ℝ) s = ENNReal.ofReal
      ((((Finset.range (N + 1)).filter fun n => normalizedKSpan n k ∈ s).card : ℝ) /
        (N + 1)) := by
  have hm : Measurable fun n => normalizedKSpan n k := measurable_of_countable _
  change ((PMF.uniformOfFinset _ _).map _).toMeasure _ = _
  rw [PMF.toMeasure_map_apply _ _ _ hm hs, PMF.toMeasure_uniformOfFinset_apply _ _ (hm hs)]
  simp [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < N + 1 by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one]

/- ### The arithmetic input at the common scale -/

/-- All positive orders `1 ≤ k ≤ m` at the common scale `log N`: eventually at most
`(K (b - a) + η) (N + 1)` pairs `(n, k)` with `n ≤ N` have `a log N < p_(n+k) - p_n ≤ b log N`.
The constant `K` does not depend on `m`, `a`, `b` or `η`. -/
def AllOrderSpacingBound (K : ℝ) : Prop :=
  ∀ m : ℕ, ∀ a b : ℝ, 0 ≤ a → a < b → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range m, ((Finset.range (N + 1)).filter fun n =>
        a * Real.log N < primeSpacing n (j + 1) ∧
          (primeSpacing n (j + 1) : ℝ) ≤ b * Real.log N).card : ℝ) ≤ (K * (b - a) + η) * (N + 1)

/-- The accepted all-orders prime-pair count (`exists_spacingPairCount_le`) gives the
common-scale bound with one constant. -/
theorem exists_allOrderSpacingBound : ∃ K : ℝ≥0, AllOrderSpacingBound K := by
  obtain ⟨K, hK, h⟩ := exists_spacingPairCount_le
  refine ⟨⟨K, hK.le⟩, fun m a b ha hab η hη => ?_⟩
  filter_upwards [h a b ha hab] with N hN
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hfilter : ∀ k, ((Finset.range (N + 1)).filter fun n =>
      a * Real.log N < primeSpacing n k ∧ (primeSpacing n k : ℝ) ≤ b * Real.log N) =
      (Finset.range (N + 1)).filter fun n =>
        primeSpacing n k ∈ Finset.Ioc ⌊a * Real.log N⌋₊ ⌊b * Real.log N⌋₊ := by
    intro k
    refine Finset.filter_congr fun n _ => ?_
    rw [Finset.mem_Ioc, Nat.floor_lt (mul_nonneg ha hlog),
      Nat.le_floor_iff (mul_nonneg (ha.trans hab.le) hlog)]
  have hsum : ∑ j ∈ range m, ((Finset.range (N + 1)).filter fun n =>
        a * Real.log N < primeSpacing n (j + 1) ∧
          (primeSpacing n (j + 1) : ℝ) ≤ b * Real.log N).card ≤
      spacingPairCount N ⌊a * Real.log N⌋₊ ⌊b * Real.log N⌋₊ := by
    simp only [hfilter]
    rw [← Finset.sum_image (f := fun k => ((Finset.range (N + 1)).filter fun n =>
        primeSpacing n k ∈ Finset.Ioc ⌊a * Real.log N⌋₊ ⌊b * Real.log N⌋₊).card)
      (s := range m) (g := fun j => j + 1) (fun x _ y _ hxy => by simpa using hxy)]
    refine sum_card_primeSpacing_mem_Ioc_le _ _ _ _ fun k hk => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
    omega
  have hη0 : 0 ≤ η * (N + 1) := by positivity
  calc (∑ j ∈ range m, ((Finset.range (N + 1)).filter fun n =>
        a * Real.log N < primeSpacing n (j + 1) ∧
          (primeSpacing n (j + 1) : ℝ) ≤ b * Real.log N).card : ℝ)
      ≤ (spacingPairCount N ⌊a * Real.log N⌋₊ ⌊b * Real.log N⌋₊ : ℝ) := by
        exact_mod_cast hsum
    _ ≤ K * (b - a) * (N + 1) := hN
    _ ≤ ((⟨K, hK.le⟩ : ℝ≥0) * (b - a) + η) * (N + 1) := by
        change K * (b - a) * (N + 1) ≤ (K * (b - a) + η) * (N + 1)
        rw [add_mul]
        linarith

/-- At most `δ N + 1` indices `n ≤ N` satisfy `n < δ N`. -/
theorem card_filter_lt_mul_le {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    ((((Finset.range (N + 1)).filter fun n : ℕ => (n : ℝ) < δ * N).card : ℕ) : ℝ) ≤ δ * N + 1 := by
  have hsub : ((Finset.range (N + 1)).filter fun n : ℕ => (n : ℝ) < δ * N) ⊆
      Finset.range (⌊δ * N⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_floor hn.2.le
  calc ((((Finset.range (N + 1)).filter fun n : ℕ => (n : ℝ) < δ * N).card : ℕ) : ℝ)
      ≤ ((⌊δ * N⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range _).le
    _ ≤ δ * N + 1 := by
        push_cast
        gcongr
        exact Nat.floor_le (by positivity)

/-- The local-scale count of the first `m` orders is eventually at most
`(K (b - a) + η) (N + 1)`. -/
theorem eventually_sum_card_orderSpacing_le {K : ℝ} (hK : AllOrderSpacingBound K) (hK0 : 0 ≤ K)
    (m : ℕ) {a b : ℝ} (hab : a < b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (∑ j ∈ range m, ((Finset.range (N + 1)).filter fun n =>
        normalizedKSpan n (j + 1) ∈ Ioo a b).card : ℝ) ≤ (K * (b - a) + η) * (N + 1) := by
  rcases le_or_gt b 0 with hb | hb
  · refine Eventually.of_forall fun N => ?_
    have hempty : ∀ j, ((Finset.range (N + 1)).filter fun n =>
        normalizedKSpan n (j + 1) ∈ Ioo a b) = ∅ := by
      intro j
      refine Finset.filter_false_of_mem fun n _ hn => ?_
      linarith [hn.2, normalizedKSpan_nonneg n (j + 1)]
    simp only [hempty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero]
    have : 0 ≤ K * (b - a) := mul_nonneg hK0 (by linarith)
    positivity
  set A : ℝ := max a 0 with hA
  set ε : ℝ := η / (3 * (K + 1)) with hε
  have hεpos : 0 < ε := by positivity
  set a' : ℝ := max (A - ε) 0 with ha'
  set δ : ℝ := η / (6 * (m + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hAb : A < b := max_lt hab hb
  have ha'b : a' < b := max_lt (by linarith) hb
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hK m a' b (le_max_right _ _) ha'b (η / 3) (by positivity),
    hlog.eventually_ge_atTop (A * (-Real.log δ) / ε),
    hN.eventually_ge_atTop (2 / δ), hN.eventually_ge_atTop (6 * m / η)]
    with N hcount hlogN hδN hmN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hδN
  have hδN2 : 2 ≤ δ * N := by
    rw [div_le_iff₀ hδpos] at hδN; linarith
  -- each local-scale index with `n ≥ δ N` is a common-scale index
  have hsub : ∀ j, ((Finset.range (N + 1)).filter fun n =>
      normalizedKSpan n (j + 1) ∈ Ioo a b) ⊆
      ((Finset.range (N + 1)).filter fun n : ℕ => (n : ℝ) < δ * N) ∪
      ((Finset.range (N + 1)).filter fun n =>
        a' * Real.log N < primeSpacing n (j + 1) ∧
          (primeSpacing n (j + 1) : ℝ) ≤ b * Real.log N) := by
    intro j n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnN, hna, hnb⟩ := hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hsmall : (n : ℝ) < δ * N
    · exact Or.inl ⟨hnN, hsmall⟩
    right
    push Not at hsmall
    have hn2 : (2 : ℝ) ≤ n := hδN2.trans hsmall
    have hnle : (n : ℝ) ≤ N := by
      have := Finset.mem_range.mp hnN
      exact_mod_cast Nat.lt_succ_iff.mp this
    have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
    have hlognN : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) hnle
    have hlogδN : Real.log δ + Real.log N ≤ Real.log n := by
      rw [← Real.log_mul hδpos.ne' hNpos.ne']
      exact Real.log_le_log (by positivity) hsmall
    have hS1 : (1 : ℝ) ≤ primeSpacing n (j + 1) := by
      exact_mod_cast (show 1 ≤ j + 1 by omega).trans (order_le_primeSpacing n (j + 1))
    unfold normalizedKSpan at hna hnb
    rw [lt_div_iff₀ hlogn] at hna
    rw [div_lt_iff₀ hlogn] at hnb
    refine ⟨hnN, ?_, ?_⟩
    · rcases le_total (A - ε) 0 with hAε | hAε
      · rw [ha', max_eq_right hAε, zero_mul]; linarith
      · rw [ha', max_eq_left hAε]
        have hApos : 0 < A := by linarith
        have haA : a = A := by
          rcases le_total a 0 with ha0 | ha0
          · rw [hA, max_eq_right ha0] at hApos; exact absurd hApos (lt_irrefl 0)
          · rw [hA, max_eq_left ha0]
        have h1 : A * (-Real.log δ) ≤ ε * Real.log N := by
          rw [div_le_iff₀ hεpos] at hlogN; linarith
        have h2 : A * (Real.log δ + Real.log N) ≤ A * Real.log n :=
          mul_le_mul_of_nonneg_left hlogδN hApos.le
        rw [← haA] at h1 h2 ⊢
        nlinarith
    · exact hnb.le.trans (mul_le_mul_of_nonneg_left hlognN hb.le)
  have hcard : ∀ j, (((Finset.range (N + 1)).filter fun n =>
      normalizedKSpan n (j + 1) ∈ Ioo a b).card : ℝ) ≤
      (δ * N + 1) + (((Finset.range (N + 1)).filter fun n =>
        a' * Real.log N < primeSpacing n (j + 1) ∧
          (primeSpacing n (j + 1) : ℝ) ≤ b * Real.log N).card : ℝ) := by
    intro j
    calc (((Finset.range (N + 1)).filter fun n =>
          normalizedKSpan n (j + 1) ∈ Ioo a b).card : ℝ)
        ≤ ((((Finset.range (N + 1)).filter fun n : ℕ => (n : ℝ) < δ * N).card +
            ((Finset.range (N + 1)).filter fun n =>
              a' * Real.log N < primeSpacing n (j + 1) ∧
                (primeSpacing n (j + 1) : ℝ) ≤ b * Real.log N).card : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card (hsub j)).trans (Finset.card_union_le _ _)
      _ ≤ _ := by
          push_cast
          gcongr
          exact card_filter_lt_mul_le hδpos.le N
  have hsmallsum : (m : ℝ) * (δ * N + 1) ≤ η / 3 * (N + 1) := by
    have h1 : (m : ℝ) * δ ≤ η / 6 := by
      rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : (m : ℝ) ≤ η / 6 * N := by
      rw [div_le_iff₀ hη] at hmN; linarith
    nlinarith
  have hKε : K * (b - a') ≤ K * (b - a) + η / 3 := by
    have h1 : b - a' ≤ b - a + ε := by
      have : A - ε ≤ a' := le_max_left _ _
      have : a ≤ A := le_max_left _ _
      linarith
    have h2 : K * ε ≤ η / 3 := by
      rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  calc (∑ j ∈ range m, ((Finset.range (N + 1)).filter fun n =>
        normalizedKSpan n (j + 1) ∈ Ioo a b).card : ℝ)
      ≤ ∑ j ∈ range m, ((δ * N + 1) + (((Finset.range (N + 1)).filter fun n =>
        a' * Real.log N < primeSpacing n (j + 1) ∧
          (primeSpacing n (j + 1) : ℝ) ≤ b * Real.log N).card : ℝ)) :=
        Finset.sum_le_sum fun j _ => hcard j
    _ = m * (δ * N + 1) + ∑ j ∈ range m, (((Finset.range (N + 1)).filter fun n =>
        a' * Real.log N < primeSpacing n (j + 1) ∧
          (primeSpacing n (j + 1) : ℝ) ≤ b * Real.log N).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ η / 3 * (N + 1) + (K * (b - a') + η / 3) * (N + 1) := add_le_add hsmallsum hcount
    _ ≤ (K * (b - a) + η) * (N + 1) := by nlinarith

/- ### Weak limits -/

variable {K : ℝ≥0} {φ : ℕ → ℕ} {m : ℕ} {ν : ℕ → ProbabilityMeasure ℝ}

/-- Under the all-order bound, the weak limits of the first `m` spacing laws give each open
interval total mass at most `K (b - a)`. -/
theorem sum_measure_Ioo_le_of_allOrderSpacingBound (hK : AllOrderSpacingBound K)
    (hφ : Tendsto φ atTop atTop)
    (hν : ∀ j < m, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j)))
    {a b : ℝ} (hab : a < b) :
    ∑ j ∈ range m, (ν j : Measure ℝ) (Ioo a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  refine sum_le_of_le_liminf (L := atTop)
    (f := fun j i => (empiricalKSpanLaw (j + 1) (φ i) : Measure ℝ) (Ioo a b))
    (fun j hj => ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hν j hj) isOpen_Ioo)
    (fun j _ => measure_ne_top _ _) fun η hη => ?_
  refine (hφ.eventually (eventually_sum_card_orderSpacing_le hK K.2 m hab (η := η)
    (by exact_mod_cast hη))).mono fun i hi => ?_
  simp only [empiricalKSpanLaw_apply _ _ measurableSet_Ioo]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← Finset.sum_div]
  refine (ENNReal.ofReal_le_ofReal (q := K * (b - a) + η) ?_).trans ?_
  · rw [div_le_iff₀ (by positivity)]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hi
    congr 2
    exact Finset.filter_congr_decidable _ _ _
  · exact ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

/-- Under the all-order bound, the weak limits of the first `m` spacing laws give each
half-open interval total mass at most `K (b - a)`. -/
theorem sum_measure_Ioc_le_of_allOrderSpacingBound (hK : AllOrderSpacingBound K)
    (hφ : Tendsto φ atTop atTop)
    (hν : ∀ j < m, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j)))
    {a b : ℝ} (hab : a < b) :
    ∑ j ∈ range m, (ν j : Measure ℝ) (Ioc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  set t : ℝ := η / (K + 1) with ht
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have htpos : 0 < t := by positivity
  have hKt : (K : ℝ) * t ≤ η := by
    rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [K.2]
  calc ∑ j ∈ range m, (ν j : Measure ℝ) (Ioc a b)
      ≤ ∑ j ∈ range m, (ν j : Measure ℝ) (Ioo a (b + t)) :=
        Finset.sum_le_sum fun j _ => measure_mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    _ ≤ ENNReal.ofReal (K * (b + t - a)) :=
        sum_measure_Ioo_le_of_allOrderSpacingBound hK hφ hν (by linarith)
    _ ≤ ENNReal.ofReal (K * (b - a)) + ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by nlinarith [K.2]) hη'.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = ENNReal.ofReal (K * (b - a)) + η := by rw [ENNReal.ofReal_coe_nnreal]

/-- **Summed domination.** Under the all-order bound, if `μ_{j+1, φ i} → ν_j` weakly for every
`j < m`, then `∑_{j<m} ν_j ≤ K • volume`. The constant does not depend on `m`. -/
theorem sum_le_smul_volume_of_allOrderSpacingBound (hK : AllOrderSpacingBound K)
    (hφ : Tendsto φ atTop atTop)
    (hν : ∀ j < m, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) :
    ∑ j ∈ range m, (ν j : Measure ℝ) ≤ K • (volume : Measure ℝ) := by
  have : IsFiniteMeasure (∑ j ∈ range m, (ν j : Measure ℝ)) :=
    ⟨by
      rw [Measure.coe_finsetSum, Finset.sum_apply]
      exact ENNReal.sum_lt_top.mpr fun j _ => measure_lt_top _ _⟩
  refine finiteMeasure_le_smul_volume_of_Ioc fun a b hab => ?_
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  exact sum_measure_Ioc_le_of_allOrderSpacingBound hK hφ hν hab

/-- **Countable summed domination.** Under the all-order bound, if `μ_{j+1, φ i} → ν_j` weakly
for every `j`, then `∑_j ν_j ≤ K • volume`. -/
theorem measure_sum_le_smul_volume_of_allOrderSpacingBound (hK : AllOrderSpacingBound K)
    (hφ : Tendsto φ atTop atTop)
    (hν : ∀ j, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) :
    Measure.sum (fun j => (ν j : Measure ℝ)) ≤ K • (volume : Measure ℝ) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.sum_apply _ hs, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m => ?_
  have h := sum_le_smul_volume_of_allOrderSpacingBound hK hφ (m := m) fun j _ => hν j
  calc ∑ j ∈ range m, (ν j : Measure ℝ) s = (∑ j ∈ range m, (ν j : Measure ℝ)) s := by
        rw [Measure.coe_finsetSum, Finset.sum_apply]
    _ ≤ (K • (volume : Measure ℝ)) s := Measure.le_iff'.mp h s

/- ### The unconditional statements -/

/-- **Summed domination, finite and countable.** One `K` works for every `m`: if along some
`φ i → ∞` the laws `μ_{j+1, φ i}` of `(p_(n+j+1) - p_n) / log n` converge weakly to `ν_j` for
all `j < m`, then `∑_{j<m} ν_j ≤ K • volume`; if they converge for all `j`, then
`∑_j ν_j ≤ K • volume`. -/
theorem exists_spacingLimits_le_smul_volume : ∃ K : ℝ≥0,
    (∀ m : ℕ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ j < m, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) →
        ∑ j ∈ range m, (ν j : Measure ℝ) ≤ K • (volume : Measure ℝ)) ∧
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ j, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) →
        Measure.sum (fun j => (ν j : Measure ℝ)) ≤ K • (volume : Measure ℝ)) := by
  obtain ⟨K, hK⟩ := exists_allOrderSpacingBound
  exact ⟨K, fun _ _ hφ _ hν => sum_le_smul_volume_of_allOrderSpacingBound hK hφ hν,
    fun _ hφ _ hν => measure_sum_le_smul_volume_of_allOrderSpacingBound hK hφ hν⟩

/-- **Summed domination.** One `K`, independent of `m`, bounds `∑_{j<m} ν_j` for all
simultaneous weak limits `ν_j` of the spacing laws of orders `1, …, m`. -/
theorem exists_sum_le_smul_volume : ∃ K : ℝ≥0, ∀ m : ℕ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    ∀ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ j < m, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) →
        ∑ j ∈ range m, (ν j : Measure ℝ) ≤ K • (volume : Measure ℝ) :=
  exists_spacingLimits_le_smul_volume.imp fun _ h => h.1

/-- **Countable summed domination.** -/
theorem exists_measure_sum_le_smul_volume : ∃ K : ℝ≥0, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    ∀ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ j, Tendsto (fun i => empiricalKSpanLaw (j + 1) (φ i)) atTop (𝓝 (ν j))) →
        Measure.sum (fun j => (ν j : Measure ℝ)) ≤ K • (volume : Measure ℝ) :=
  exists_spacingLimits_le_smul_volume.imp fun _ h => h.2

end ErdosSwarm.Erdos5
