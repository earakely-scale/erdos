import ErdosSwarm.Erdos5EmpiricalLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Atomless subsequential limits of the empirical prime-gap laws

Every weak subsequential limit of `empiricalGapLaw` gives each point mass zero if and only if
short intervals capture uniformly little empirical mass: for each `ε > 0` there is a radius
`δ > 0` such that, for all large `N`, every closed interval of radius `δ` has empirical mass at
most `ε`. Neither side assumes Erdős #234 or weak convergence of the full sequence.

The forward direction extracts, from a failure of the uniform bound, intervals of shrinking radius
whose centers stay bounded by the tail bound, then a convergent subsequence of centers and of laws.
The closed-set Portmanteau inequality puts mass at least `ε` on the limit of the centers. The
reverse direction is the open-set Portmanteau inequality.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ErdosSwarm.Erdos5

/-- Uniformly small empirical mass on short closed intervals forces every weak subsequential limit
to give every singleton mass zero. -/
theorem nullSingletonClass_of_uniform_small_mass
    (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : ℝ,
      (empiricalGapLaw N : Measure ℝ).real (Icc (x - δ) (x + δ)) ≤ ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    NullSingletonClass (μ : Measure ℝ) := by
  constructor
  intro x
  have key : ∀ ε > (0 : ℝ), (μ : Measure ℝ) {x} ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, hN⟩ := h ε hε
    have hk : ∀ᶠ k in atTop,
        (empiricalGapLaw (φ k) : Measure ℝ) (Ioo (x - δ) (x + δ)) ≤ ENNReal.ofReal ε :=
      (hφ.tendsto_atTop.eventually hN).mono fun k hk =>
        (measure_mono Ioo_subset_Icc_self).trans
          ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le).mpr (hk x))
    calc (μ : Measure ℝ) {x} ≤ (μ : Measure ℝ) (Ioo (x - δ) (x + δ)) :=
          measure_mono (singleton_subset_iff.mpr ⟨by linarith, by linarith⟩)
      _ ≤ atTop.liminf fun k => (empiricalGapLaw (φ k) : Measure ℝ) (Ioo (x - δ) (x + δ)) :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_Ioo
      _ ≤ ENNReal.ofReal ε := liminf_le_of_frequently_le' hk.frequently
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  simpa using key ε (by exact_mod_cast hε)

/-- If every weak subsequential limit of the empirical laws is atomless, then short closed
intervals capture uniformly little empirical mass. -/
theorem uniform_small_mass_of_forall_nullSingletonClass
    (h : ∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure ℝ), StrictMono φ →
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) → NullSingletonClass (μ : Measure ℝ)) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : ℝ,
      (empiricalGapLaw N : Measure ℝ).real (Icc (x - δ) (x + δ)) ≤ ε := by
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, hfreq⟩ := hne
  have hP : ∀ j : ℕ, ∃ᶠ N in atTop, ∃ x : ℝ, ε <
      (empiricalGapLaw N : Measure ℝ).real (Icc (x - 1 / ((j : ℝ) + 1)) (x + 1 / ((j : ℝ) + 1))) :=
    fun j => hfreq _ (by positivity)
  obtain ⟨N, hNmono, hN⟩ := extraction_forall_of_frequently hP
  choose x hx using hN
  -- The tail bound keeps the centers in a fixed compact interval.
  obtain ⟨B, hB, htail⟩ := empiricalGapLaw_tail_bound
  have hT : (0 : ℝ) < 2 * B / ε := by positivity
  have hxT : ∀ j, x j ∈ Icc (-1) (2 * B / ε + 1) := by
    intro j
    by_contra hj
    have hd : 1 / ((j : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
    have hsub : Icc (x j - 1 / ((j : ℝ) + 1)) (x j + 1 / ((j : ℝ) + 1)) ⊆
        (Icc 0 (2 * B / ε))ᶜ := by
      intro y hy hyT
      simp only [mem_Icc, not_and_or, not_le] at hj
      rcases hj with hj | hj
      · linarith [hy.2, hyT.1]
      · linarith [hy.1, hyT.2]
    have h2 : (empiricalGapLaw (N j) : Measure ℝ).real (Icc 0 (2 * B / ε))ᶜ ≤ B / (2 * B / ε) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (htail (N j) _ hT)
    have h3 := measureReal_mono (μ := (empiricalGapLaw (N j) : Measure ℝ)) hsub
    have h4 : B / (2 * B / ε) = ε / 2 := by field_simp
    linarith [hx j]
  -- Extract convergent centers, then weakly convergent laws.
  obtain ⟨a, -, ψ, hψ, hxa⟩ := isCompact_Icc.tendsto_subseq hxT
  obtain ⟨μ, ψ', hψ', hμ⟩ := exists_tendsto_empiricalGapLaw_subseq (N ∘ ψ)
  have hnull := h (fun k => N (ψ (ψ' k))) μ (hNmono.comp (hψ.comp hψ')) hμ
  have hj : Tendsto (fun k => ψ (ψ' k)) atTop atTop := (hψ.comp hψ').tendsto_atTop
  have hxa' : Tendsto (fun k => x (ψ (ψ' k))) atTop (𝓝 a) := hxa.comp hψ'.tendsto_atTop
  have hδ : Tendsto (fun k => 1 / ((ψ (ψ' k) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hj
  -- Closed-set Portmanteau: every closed neighborhood of `a` keeps mass at least `ε`.
  have hball : ∀ r > (0 : ℝ), ENNReal.ofReal ε ≤ (μ : Measure ℝ) (Icc (a - r) (a + r)) := by
    intro r hr
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ isClosed_Icc)
    refine le_limsup_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hxa'.eventually (Ioo_mem_nhds (by linarith : a - r / 2 < a)
        (by linarith : a < a + r / 2)), hδ.eventually (Iio_mem_nhds (half_pos hr))] with k hk hdk
    have hsub : Icc (x (ψ (ψ' k)) - 1 / ((ψ (ψ' k) : ℝ) + 1))
        (x (ψ (ψ' k)) + 1 / ((ψ (ψ' k) : ℝ) + 1)) ⊆ Icc (a - r) (a + r) := by
      have h1 : a - r / 2 < x (ψ (ψ' k)) := hk.1
      have h2 : x (ψ (ψ' k)) < a + r / 2 := hk.2
      have h3 : 1 / ((ψ (ψ' k) : ℝ) + 1) < r / 2 := hdk
      exact Icc_subset_Icc (by linarith) (by linarith)
    exact (ENNReal.ofReal_le_of_le_toReal (hx (ψ (ψ' k))).le).trans (measure_mono hsub)
  -- Continuity from above at `{a}` contradicts the null singleton.
  have hlim := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure ℝ)) (s := {a})
    ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
  rw [hnull.measure_singleton a] at hlim
  have h0 : ENNReal.ofReal ε ≤ 0 := by
    refine ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Metric.cthickening_singleton _ hr.le, Real.closedBall_eq_Icc]
    exact hball r hr
  exact (ENNReal.ofReal_pos.mpr hε).ne' (nonpos_iff_eq_zero.mp h0)

/-- **Atomless subsequential limits.** Every weak subsequential limit of the empirical laws of the
normalized prime gaps gives every singleton mass zero if and only if, for every `ε > 0`, some
radius `δ > 0` makes every closed interval of radius `δ` carry empirical mass at most `ε` for all
large `N`, uniformly in the center. -/
theorem forall_nullSingletonClass_iff_uniform_small_mass :
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure ℝ), StrictMono φ →
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) →
        NullSingletonClass (μ : Measure ℝ)) ↔
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : ℝ,
      (empiricalGapLaw N : Measure ℝ).real (Icc (x - δ) (x + δ)) ≤ ε :=
  ⟨uniform_small_mass_of_forall_nullSingletonClass,
    fun h _ _ hφ hμ => nullSingletonClass_of_uniform_small_mass h hφ hμ⟩

end ErdosSwarm.Erdos5
