import ErdosSwarm.Erdos530Gap93.ProgressionPrefixes
import Mathlib.Probability.Moments.SubGaussian

/-!
# The 93/100 Sidon bound uniformly over polynomially large progressions

For `P(a,d,M) = {a + d*i | 1 ≤ i ≤ M}`, one random set `A = survivorSet ω` satisfies, almost
surely, for every fixed `D` and `ε > 0`: eventually in `M`, for all `a ≤ M ^ D` and
`1 ≤ d ≤ M ^ D`, `||A ∩ P|/M − q| < ε` and every Sidon `S ⊆ A ∩ P` has
`|S| < (93/100) √|A ∩ P|`, where `q = 186757/216000`.

At length `M` there are at most `(M ^ D + 1)²` such progressions. Reading the mask along one of
them preserves its law (`measurePreserving_infiniteDeletionLaw_comp`), so each is bad with the
probability of the plain prefix `[1,M]`. That is at most `2 exp(−2ε²M)` for the count, by
Hoeffding's inequality for the independent survival bits, plus `exp(−√M/10^10)` for a Sidon set
of the target size (`prefix_target_prob_lt`). Since `exp(−x) ≤ k!/x^k`, the union is at most a
constant times `1/M²` for large `M`, so Borel–Cantelli applies. The accepted strict slack
`(93/100)² q − κ² > 0` turns density and the absence of a target into the Sidon bound
(`card_lt_of_not_containsSidon`, `sidon_bound_affine_image`), for `ε ≤ 10⁻⁶`. Countably many
`D` and `ε = 1/(k+1)` give one mask, hence one deterministic set, for all `D` and `ε`.
-/

namespace ErdosSwarm.Erdos530Gap93

open Filter Finset MeasureTheory ProbabilityTheory ErdosSwarm.Erdos530Gap
open scoped Topology NNReal ENNReal

noncomputable section

/-- The survival indicators of the sites `1, 2, …` are mutually independent. -/
theorem keepBit_iIndep : iIndepFun keepBit (infiniteDeletionLaw delta) := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => bernoulliMeasure true false delta)
    (X := fun _ => keepVal) (fun _ => Measurable.of_discrete)
  exact h.precomp (g := fun i => i + 1) (add_left_injective 1)

theorem integral_keepBit_eq (i : ℕ) :
    ∫ ω, keepBit i ω ∂infiniteDeletionLaw delta = q :=
  (keepBit_identDistrib i).integral_eq.trans integral_keepBit

theorem keepBit_mem_Icc (i : ℕ) (ω : ℕ → Bool) : keepBit i ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold keepBit keepVal
  split_ifs <;> simp

/-- Hoeffding's lemma for one centred survival indicator. -/
theorem subG_keepBit (i : ℕ) :
    HasSubgaussianMGF (fun ω => keepBit i ω - q) (1 / 4) (infiniteDeletionLaw delta) := by
  have h := hasSubgaussianMGF_of_mem_Icc (μ := infiniteDeletionLaw delta)
    (measurable_keepBit i).aemeasurable
    (ae_of_all _ (keepBit_mem_Icc i))
  rw [integral_keepBit_eq] at h
  convert h using 1
  ext
  norm_num

theorem subG_neg_keepBit (i : ℕ) :
    HasSubgaussianMGF (fun ω => q - keepBit i ω) (1 / 4) (infiniteDeletionLaw delta) := by
  convert (subG_keepBit i).neg using 1
  ext ω
  simp

/-- The centred prefix count is a sum of independent centred indicators. -/
theorem card_prefixSurvivors_sub (M : ℕ) (ω : ℕ → Bool) :
    ((prefixSurvivors M ω).card : ℝ) - q * M = ∑ i ∈ range M, (keepBit i ω - q) := by
  rw [card_prefixSurvivors_eq_sum, Finset.sum_sub_distrib]
  simp [mul_comm]

/-- **Two-sided Hoeffding bound** for the number of survivors in `[1,M]`. -/
theorem prob_card_deviation_le (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (infiniteDeletionLaw delta).real
        {ω | t ≤ |((prefixSurvivors M ω).card : ℝ) - q * M|} ≤
      2 * Real.exp (-t ^ 2 / (2 * M * ((1 / 4 : ℝ≥0) : ℝ))) := by
  set μ := infiniteDeletionLaw delta
  have hup : μ.real {ω | t ≤ ∑ i ∈ range M, (keepBit i ω - q)} ≤
      Real.exp (-t ^ 2 / (2 * M * ((1 / 4 : ℝ≥0) : ℝ))) :=
    HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (μ := μ) (n := M) (c := 1 / 4)
      (X := fun i ω => keepBit i ω - q)
      (keepBit_iIndep.comp (fun _ x => x - q) fun _ => measurable_id.sub_const _)
      (fun i _ => subG_keepBit i) ht
  have hlo : μ.real {ω | t ≤ ∑ i ∈ range M, (q - keepBit i ω)} ≤
      Real.exp (-t ^ 2 / (2 * M * ((1 / 4 : ℝ≥0) : ℝ))) :=
    HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (μ := μ) (n := M) (c := 1 / 4)
      (X := fun i ω => q - keepBit i ω)
      (keepBit_iIndep.comp (fun _ x => q - x) fun _ => measurable_const.sub measurable_id)
      (fun i _ => subG_neg_keepBit i) ht
  have hsub : {ω | t ≤ |((prefixSurvivors M ω).card : ℝ) - q * M|} ⊆
      {ω | t ≤ ∑ i ∈ range M, (keepBit i ω - q)} ∪
        {ω | t ≤ ∑ i ∈ range M, (q - keepBit i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, card_prefixSurvivors_sub] at hω
    rcases le_abs'.1 hω with h | h
    · right
      simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib] at h ⊢
      linarith
    · left
      exact h
  calc μ.real {ω | t ≤ |((prefixSurvivors M ω).card : ℝ) - q * M|}
      ≤ μ.real ({ω | t ≤ ∑ i ∈ range M, (keepBit i ω - q)} ∪
          {ω | t ≤ ∑ i ∈ range M, (q - keepBit i ω)}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- The bad event for one prefix: the count deviates from `q M` by at least `ε M`, or the
survivors contain a Sidon set of the target size. -/
def badPrefix (ε : ℝ) (M : ℕ) : Set (ℕ → Bool) :=
  {ω | ε * M ≤ |((prefixSurvivors M ω).card : ℝ) - q * M|} ∪
    {ω | containsSidon (prefixSurvivors M ω) (target M)}

theorem measure_badPrefix_le {ε : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 2 ^ 332 ≤ M) :
    infiniteDeletionLaw delta (badPrefix ε M) ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * ε ^ 2 * M)) + Real.exp (-Real.sqrt M / 10 ^ 10)) := by
  set μ := infiniteDeletionLaw delta
  have hMpos : (0 : ℝ) < M :=
    Nat.cast_pos.mpr ((by positivity : 0 < (2 : ℕ) ^ 332).trans_le hM)
  have h1 := prob_card_deviation_le M (mul_nonneg hε (Nat.cast_nonneg M))
  have e : -(ε * M) ^ 2 / (2 * M * ((1 / 4 : ℝ≥0) : ℝ)) = -(2 * ε ^ 2 * M) := by
    have : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [this]
    field_simp
    ring
  rw [e] at h1
  have h2 : μ.real {ω | containsSidon (prefixSurvivors M ω) (target M)} ≤
      Real.exp (-Real.sqrt M / 10 ^ 10) :=
    (prefix_target_prob_lt hM).le.trans
      (div_le_self (Real.exp_pos _).le (by linarith))
  calc μ (badPrefix ε M)
      ≤ μ {ω | ε * M ≤ |((prefixSurvivors M ω).card : ℝ) - q * M|} +
          μ {ω | containsSidon (prefixSurvivors M ω) (target M)} := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {ω | ε * M ≤ |((prefixSurvivors M ω).card : ℝ) - q * M|}) +
          ENNReal.ofReal (μ.real {ω | containsSidon (prefixSurvivors M ω) (target M)}) := by
        rw [ofReal_measureReal (measure_ne_top μ _), ofReal_measureReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(2 * ε ^ 2 * M))) +
          ENNReal.ofReal (Real.exp (-Real.sqrt M / 10 ^ 10)) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = _ := (ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le).symm

theorem affine_inj (a : ℕ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun i : ℕ => a + d * i) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)

/-- Reading a mask along the progression `a + d, a + 2d, …`. -/
def progMap (a d : ℕ) (ω : ℕ → Bool) : ℕ → Bool := ω ∘ fun i => a + d * i

theorem measure_progMap_preimage_le (ε : ℝ) (a : ℕ) {d : ℕ} (hd : 0 < d) (M : ℕ) :
    infiniteDeletionLaw delta (progMap a d ⁻¹' badPrefix ε M) ≤
      infiniteDeletionLaw delta (badPrefix ε M) := by
  have hp := measurePreserving_infiniteDeletionLaw_comp delta (affine_inj a hd)
  calc infiniteDeletionLaw delta (progMap a d ⁻¹' badPrefix ε M)
      ≤ (infiniteDeletionLaw delta).map (progMap a d) (badPrefix ε M) :=
        Measure.le_map_apply hp.measurable.aemeasurable _
    _ = _ := by rw [show progMap a d = fun ω : ℕ → Bool => ω ∘ fun i => a + d * i from rfl,
        hp.map_eq]

/-- Some progression with start at most `M ^ D` and step in `[1, M ^ D]` is bad at length `M`. -/
def allBad (D : ℕ) (ε : ℝ) (M : ℕ) : Set (ℕ → Bool) :=
  ⋃ a ∈ range (M ^ D + 1), ⋃ d ∈ Icc 1 (M ^ D), progMap a d ⁻¹' badPrefix ε M

/-- Union bound over the at most `(M ^ D + 1)²` progressions. -/
theorem measure_allBad_le (D : ℕ) (ε : ℝ) (M : ℕ) :
    infiniteDeletionLaw delta (allBad D ε M) ≤
      (((M ^ D + 1) ^ 2 : ℕ) : ℝ≥0∞) * infiniteDeletionLaw delta (badPrefix ε M) := by
  set μ := infiniteDeletionLaw delta
  calc μ (allBad D ε M)
      ≤ ∑ a ∈ range (M ^ D + 1), μ (⋃ d ∈ Icc 1 (M ^ D), progMap a d ⁻¹' badPrefix ε M) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ range (M ^ D + 1), ∑ d ∈ Icc 1 (M ^ D), μ (progMap a d ⁻¹' badPrefix ε M) :=
        Finset.sum_le_sum fun a _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ range (M ^ D + 1), ∑ d ∈ Icc 1 (M ^ D), μ (badPrefix ε M) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
          measure_progMap_preimage_le ε a (Finset.mem_Icc.1 hd).1 M
    _ = (((M ^ D + 1) * M ^ D : ℕ) : ℝ≥0∞) * μ (badPrefix ε M) := by
        simp only [sum_const, card_range, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        push_cast
        ring
    _ ≤ _ := by
        gcongr
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- `exp (-x) ≤ k! / x ^ k` for `x > 0`. -/
theorem exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ k.factorial / x ^ k := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx k)]
  have := Real.pow_div_factorial_le_exp x hx.le k
  rw [div_le_iff₀ (by positivity)] at this
  linarith

/-- The real-valued tail estimate behind the Borel–Cantelli sum. -/
theorem real_tail_le (D : ℕ) {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM : 1 ≤ M)
    (hsq : 1 / (2 * ε ^ 2 * 10 ^ 10) ≤ Real.sqrt M) :
    (((M ^ D + 1) ^ 2 : ℕ) : ℝ) *
        (2 * Real.exp (-(2 * ε ^ 2 * M)) + Real.exp (-Real.sqrt M / 10 ^ 10)) ≤
      12 * (4 * D + 4).factorial * (10 ^ 10) ^ (4 * D + 4) * (1 / (M : ℝ) ^ 2) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set s := Real.sqrt M with hs_def
  set c : ℝ := 10 ^ 10 with hc_def
  have hc : 0 < c := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hMpos
  have hss : s * s = M := Real.mul_self_sqrt hMpos.le
  have he : Real.exp (-(2 * ε ^ 2 * M)) ≤ Real.exp (-s / c) := by
    apply Real.exp_le_exp.2
    have h1 : 1 ≤ 2 * ε ^ 2 * c * s := by
      rw [div_le_iff₀ (by positivity)] at hsq
      linarith
    have h2 : s / c ≤ 2 * ε ^ 2 * M := by
      rw [← hss, div_le_iff₀ hc]
      nlinarith
    rw [neg_div]
    linarith
  have hk := exp_neg_le_factorial_div (x := s / c) (by positivity) (4 * D + 4)
  have hpow : (s / c) ^ (4 * D + 4) = (M : ℝ) ^ (2 * D + 2) / c ^ (4 * D + 4) := by
    rw [div_pow, show 4 * D + 4 = 2 * (2 * D + 2) by ring, pow_mul, hs_def,
      Real.sq_sqrt hMpos.le]
  rw [hpow, ← neg_div] at hk
  have hMD : (1 : ℝ) ≤ (M : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hM)
  have hsq4 : ((M : ℝ) ^ D + 1) ^ 2 ≤ 4 * (M : ℝ) ^ (2 * D) := by
    rw [mul_comm 2 D, pow_mul]
    nlinarith
  calc (((M ^ D + 1) ^ 2 : ℕ) : ℝ) * (2 * Real.exp (-(2 * ε ^ 2 * M)) + Real.exp (-s / c))
      ≤ ((M : ℝ) ^ D + 1) ^ 2 * (3 * Real.exp (-s / c)) := by
        push_cast
        gcongr
        linarith
    _ ≤ (4 * (M : ℝ) ^ (2 * D)) *
          (3 * ((4 * D + 4).factorial / ((M : ℝ) ^ (2 * D + 2) / c ^ (4 * D + 4)))) := by
        gcongr
    _ = 12 * (4 * D + 4).factorial * c ^ (4 * D + 4) * (1 / (M : ℝ) ^ 2) := by
        field_simp
        ring

/-- For each `D` and `ε > 0`, the bad events are eventually bounded by a multiple of `1 / M²`. -/
theorem tail_bound (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ M ≥ L, infiniteDeletionLaw delta (allBad D ε M) ≤
      ENNReal.ofReal (12 * (4 * D + 4).factorial * (10 ^ 10) ^ (4 * D + 4) *
        (1 / (M : ℝ) ^ 2)) := by
  obtain ⟨L, hL⟩ := eventually_atTop.1
    (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (1 / (2 * ε ^ 2 * 10 ^ 10))).and
        ((eventually_ge_atTop (2 ^ 332 : ℕ)).and (eventually_ge_atTop (1 : ℕ))))
  refine ⟨L, fun M hM => ?_⟩
  obtain ⟨hM1, hM2, hM3⟩ := hL M hM
  calc infiniteDeletionLaw delta (allBad D ε M)
      ≤ (((M ^ D + 1) ^ 2 : ℕ) : ℝ≥0∞) * infiniteDeletionLaw delta (badPrefix ε M) :=
        measure_allBad_le D ε M
    _ ≤ (((M ^ D + 1) ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal
          (2 * Real.exp (-(2 * ε ^ 2 * M)) + Real.exp (-Real.sqrt M / 10 ^ 10)) := by
        gcongr
        exact measure_badPrefix_le hε.le hM2
    _ = ENNReal.ofReal ((((M ^ D + 1) ^ 2 : ℕ) : ℝ) *
          (2 * Real.exp (-(2 * ε ^ 2 * M)) + Real.exp (-Real.sqrt M / 10 ^ 10))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (real_tail_le D hε hM3 hM1)

/-- **Borel–Cantelli.** For each `D` and `ε > 0`, almost every mask is eventually good on
every progression with start at most `M ^ D` and step in `[1, M ^ D]`. -/
theorem ae_eventually_not_allBad (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ᶠ M : ℕ in atTop, ω ∉ allBad D ε M := by
  obtain ⟨L, hL⟩ := tail_bound D hε
  set K : ℝ := 12 * (4 * D + 4).factorial * (10 ^ 10) ^ (4 * D + 4)
  let E : ℕ → Set (ℕ → Bool) := fun M => if L ≤ M then allBad D ε M else ∅
  have hsum : Summable fun M : ℕ => K * (1 / (M : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left K
  have hE : ∑' M, infiniteDeletionLaw delta (E M) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' M : ℕ, K * (1 / (M : ℝ) ^ 2))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun M => by positivity) hsum]
    refine ENNReal.tsum_le_tsum fun M => ?_
    by_cases h : L ≤ M
    · simp only [E, if_pos h]
      exact hL M h
    · simp only [E, if_neg h, measure_empty]
      exact zero_le
  filter_upwards [ae_eventually_notMem hE] with ω hω
  filter_upwards [hω, eventually_ge_atTop L] with M hM hLM
  simpa [E, hLM] using hM

theorem progressionPrefix_zero_one (M : ℕ) : progressionPrefix 0 1 M = Set.Icc 1 M := by
  simp [progressionPrefix]

/-- **Deterministic step.** Outside `allBad D ε M`, with `ε ≤ 10⁻⁶`, every progression with
start at most `M ^ D` and step in `[1, M ^ D]` has relative density within `ε` of `q` and obeys
the 93/100 Sidon bound. -/
theorem good_of_not_allBad {D : ℕ} {ε : ℝ} (hε0 : ε ≤ 1 / 10 ^ 6) {M : ℕ} (hM : 0 < M)
    {ω : ℕ → Bool} (hω : ω ∉ allBad D ε M) {a d : ℕ} (ha : a ≤ M ^ D) (hd1 : 1 ≤ d)
    (hd : d ≤ M ^ D) :
    |((survivorSet ω ∩ progressionPrefix a d M).ncard : ℝ) / M - q| < ε ∧
      ∀ S ⊆ survivorSet ω ∩ progressionPrefix a d M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a d M).ncard := by
  have hdpos : 0 < d := hd1
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : (ω ∘ fun i => a + d * i) ∉ badPrefix ε M := fun h =>
    hω (Set.mem_iUnion₂.2 ⟨a, Finset.mem_range.2 (Nat.lt_succ_of_le ha),
      Set.mem_iUnion₂.2 ⟨d, Finset.mem_Icc.2 ⟨hd1, hd⟩, h⟩⟩)
  simp only [badPrefix, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hb
  obtain ⟨hdev, hno⟩ := hb
  rw [survivorSet_inter_progressionPrefix ω a hdpos M]
  set B := prefixSurvivors M (ω ∘ fun i => a + d * i) with hB_def
  have hB : (q - ε) * M < B.card := by
    have := (abs_lt.1 hdev).1
    linarith
  have hdense : kappa ^ 2 * M < (93 / 100) ^ 2 * B.card := by
    have hs := slack_eq
    have hk : kappa ^ 2 = (93 / 100) ^ 2 * q - 352382219 / 182250000000000 := by linarith
    have hgap : (93 / 100 : ℝ) ^ 2 * ((q - ε) * M) - kappa ^ 2 * M =
        (352382219 / 182250000000000 - (93 / 100) ^ 2 * ε) * M := by
      rw [hk]
      ring
    have hpos : 0 < (352382219 / 182250000000000 - (93 / 100 : ℝ) ^ 2 * ε) * M :=
      mul_pos (by nlinarith) hMpos
    have := mul_lt_mul_of_pos_left hB (by norm_num : (0 : ℝ) < (93 / 100) ^ 2)
    linarith
  refine ⟨?_, fun S hS hSid => sidon_bound_affine_image a hdpos B
    (fun T hT hTs => card_lt_of_not_containsSidon hdense hno hT hTs) S hS hSid⟩
  rw [Set.ncard_image_of_injective _ (affine_inj a hdpos), Set.ncard_coe_finset]
  have heq : (B.card : ℝ) / M - q = ((B.card : ℝ) - q * M) / M := by
    field_simp
  rw [heq, abs_div, abs_of_pos hMpos, div_lt_iff₀ hMpos]
  exact hdev

/-- **Almost-sure uniform statement.** Almost every mask satisfies, for every `D` and `ε > 0`,
eventually in `M`: every progression with start at most `M ^ D` and step in `[1, M ^ D]` has
relative density within `ε` of `q` and obeys the 93/100 Sidon bound. -/
theorem ae_uniform_density_and_sidon_bound :
    ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ D : ℕ, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
      ∀ a d : ℕ, a ≤ M ^ D → 1 ≤ d → d ≤ M ^ D →
        |((survivorSet ω ∩ progressionPrefix a d M).ncard : ℝ) / M - q| < ε ∧
        ∀ S ⊆ survivorSet ω ∩ progressionPrefix a d M, IsSidon S →
          (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a d M).ncard := by
  have h : ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ D k : ℕ, ∀ᶠ M : ℕ in atTop,
      ω ∉ allBad D (min (1 / ((k : ℝ) + 1)) (1 / 10 ^ 6)) M :=
    ae_all_iff.2 fun D => ae_all_iff.2 fun k =>
      ae_eventually_not_allBad D (lt_min (by positivity) (by norm_num))
  filter_upwards [h] with ω hω D ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω D k, eventually_gt_atTop 0] with M hM hMpos a d ha hd1 hd
  obtain ⟨h1, h2⟩ := good_of_not_allBad (min_le_right _ _) hMpos hM ha hd1 hd
  exact ⟨h1.trans_le ((min_le_left _ _).trans hk.le), h2⟩

/-- **Erdős #530 at 93/100, uniformly over polynomially large progressions.** One set `A` of
positive integers has natural density `186757/216000`, and for every `D` and `ε > 0`,
eventually in `M`, every progression `a + d, …, a + Md` with `a ≤ M ^ D` and `1 ≤ d ≤ M ^ D`
meets `A` in relative density within `ε` of `186757/216000`, and every Sidon subset `S` of
`A ∩ P(a,d,M)` has `|S| < (93/100) √|A ∩ P(a,d,M)|`. -/
theorem exists_density_set_uniform_sidon_bound :
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧
      Tendsto (fun M : ℕ => ((A ∩ Set.Icc 1 M).ncard : ℝ) / M) atTop
        (𝓝 (186757 / 216000)) ∧
      ∀ D : ℕ, ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ a d : ℕ, a ≤ M ^ D → 1 ≤ d → d ≤ M ^ D →
        |((A ∩ progressionPrefix a d M).ncard : ℝ) / M - 186757 / 216000| < ε ∧
        ∀ S ⊆ A ∩ progressionPrefix a d M, IsSidon S →
          (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix a d M).ncard := by
  obtain ⟨ω, hω⟩ := ae_uniform_density_and_sidon_bound.exists
  refine ⟨survivorSet ω, fun _ hi => hi.1, ?_, by simpa only [q_eq] using hω⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hω 0 ε hε] with M hM
  have h := (hM 0 1 (by simp) le_rfl (by simp)).1
  rw [progressionPrefix_zero_one, q_eq] at h
  rwa [Real.dist_eq]

end

end ErdosSwarm.Erdos530Gap93
