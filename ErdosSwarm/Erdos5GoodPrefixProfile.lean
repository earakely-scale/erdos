import ErdosSwarm.Erdos5GapMassProfile
import ErdosSwarm.Erdos5WeakDensity

/-!
# Small normalized gaps in every long prefix of mean at most `1 + ε`

Fix a sieve constant `K`, a cutoff `c ≥ 0`, and a threshold strictly below
`gapMassProfile K c`. Some positive tolerance `ε` makes the proportion of normalized
gaps in `(0,c)` exceed that threshold at every sufficiently large prefix of mean at
most `1 + ε`.

If there were counterexamples for every tolerance, a sequence of them would have a
weak limit with first moment at most one. On the same sequence, the interval masses
converge to the limiting mass, which is bounded below by the accepted profile.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ErdosSwarm.Erdos5

/-- Along a fixed weakly convergent sequence of empirical laws, an asymptotic upper bound
on the corresponding prefix means bounds the first moment of that particular limit. -/
private theorem lintegral_le_of_prefixMean_bound {μ : ProbabilityMeasure ℝ} {n : ℕ → ℕ}
    {u : ℕ → ℝ} {M : ℝ} (hlim : Tendsto (fun k => empiricalGapLaw (n k)) atTop (𝓝 μ))
    (hu : Tendsto u atTop (𝓝 M)) (hbound : ∀ᶠ k in atTop, normalizedGapMean (n k + 1) ≤ u k) :
    (∫⁻ x : ℝ, ENNReal.ofReal x ∂(μ : Measure ℝ)) ≤ ENNReal.ofReal M := by
  have htrunc (R : ℕ) :
      (∫⁻ x, ENNReal.ofReal (min x (R : ℝ)) ∂(μ : Measure ℝ)) ≤ ENNReal.ofReal M := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim) (clampAt R)
    apply le_of_tendsto_of_tendsto ht ((ENNReal.continuous_ofReal.tendsto M).comp hu)
    exact hbound.mono fun k hk =>
      (lintegral_min_empiricalGapLaw_le (n k) R).trans (ENNReal.ofReal_le_ofReal hk)
  apply le_of_tendsto' (x := atTop) _ htrunc
  apply lintegral_tendsto_of_tendsto_of_monotone (fun _ => by fun_prop)
  · exact ae_of_all _ fun x _ _ hij =>
      ENNReal.ofReal_le_ofReal (min_le_min_left x (Nat.cast_le.mpr hij))
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x] with n hn
    rw [min_eq_left hn]

/-- For each threshold below the sharp profile at `c`, some positive tolerance ensures that
every sufficiently long prefix of mean at most `1 + ε` exceeds the threshold in `(0,c)`. -/
theorem exists_pos_eventually_lt_partialDensity_of_mean_le {K : ℝ≥0} (hK : SieveBound K)
    {c θ : ℝ} (hc : 0 ≤ c) (hθ : θ < gapMassProfile K c) :
    ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε →
      θ < {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Ioo 0 c}.partialDensity univ N := by
  let A := {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Ioo 0 c}
  change ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε →
    θ < A.partialDensity univ N
  by_contra! hbad
  -- The law at index N samples precisely the prefix of length N + 1.
  have hfre (k : ℕ) : ∃ᶠ N : ℕ in atTop,
      normalizedGapMean (N + 1) ≤ 1 + 1 / ((k : ℝ) + 1) ∧ A.partialDensity univ (N + 1) ≤ θ := by
    have h := hbad (1 / ((k : ℝ) + 1)) (by positivity)
    rwa [← map_add_atTop_eq_nat 1, frequently_map] at h
  obtain ⟨n, hn, hbadPrefix⟩ := extraction_forall_of_frequently hfre
  obtain ⟨μ, ψ, hψ, hlim⟩ := exists_tendsto_empiricalGapLaw_subseq n
  have hu : Tendsto (fun k => 1 + 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hψ.tendsto_atTop).const_add 1
  have hmom := lintegral_le_of_prefixMean_bound hlim hu
    (Eventually.of_forall fun k => (hbadPrefix (ψ k)).1)
  obtain ⟨hdens, hprofile⟩ := tendsto_gapMassProfile_le_of_tendsto hK (hn.comp hψ) hlim hmom hc
  have hle : (μ : Measure ℝ).real (Ioo 0 c) ≤ θ := by
    apply le_of_tendsto' hdens
    intro k
    rw [empiricalGapLaw_real_eq_partialDensity _ measurableSet_Ioo]
    exact (hbadPrefix (ψ k)).2
  exact hθ.not_ge (hprofile.trans hle)

end ErdosSwarm.Erdos5
