import ErdosSwarm.Erdos5Limit
import ErdosSwarm.Erdos5GapDensity
import FormalConjectures.ErdosProblems.«5»
import FormalConjectures.ErdosProblems.«234»
import FormalConjecturesForMathlib.Data.Set.Density

/-!
# Erdős #5 and #234: properties of a candidate gap distribution

Let `f : ℝ≥0 → ℝ` satisfy the density clause of FC `Erdos234.erdos_234`: for every `c`, the
indices `n` with `primeGap n / log n < c` have natural density `f c`. Nothing here assumes that
such an `f` exists; every result takes the density clause as an explicit hypothesis `hf`.

* `gapDistribution_zero`: `f 0 = 0` (normalized gaps are nonnegative).
* `gapDistribution_monotone`: `f` is monotone.
* `exists_gapDistribution_tail`: there is `C > 0` with `1 - C / c ≤ f c ≤ 1` for all `c > 0`
  (from the accepted Markov bound `exists_eventually_card_le`).
* `tendsto_gapDistribution_atTop`: `f c → 1` as `c → ∞`.
* `exists_mem_limitPointSet_Icc_of_lt`: if `f a < f b` then `[a, b]` contains a limit point of
  the normalized gaps, since the gaps in `[a, b)` then have positive density.
* `erdos_5_of_strictMono`: if `f` is strictly increasing then the FC statement `erdos_5` holds.

Strict increase is a genuinely stronger hypothesis than the continuity asked for in #234:
a continuous distribution function may be constant on an interval (for example
`c ↦ min c 1`), and then the argument above gives no limit point in that interval.
-/

open Real Filter Topology Finset
open scoped NNReal

namespace ErdosSwarm.Erdos5

/-- Natural density is additive on a difference `B \ A` with `A ⊆ B`. -/
theorem hasDensity_diff {A B : Set ℕ} {α β : ℝ} (hAB : A ⊆ B) (hA : A.HasDensity α)
    (hB : B.HasDensity β) : (B \ A).HasDensity (β - α) := by
  classical
  unfold Set.HasDensity at hA hB ⊢
  refine (hB.sub hA).congr fun N => ?_
  simp only [partialDensity_univ_eq]
  rw [← sub_div]
  congr 1
  have h := card_filter_add_card_filter_not (s := (range N).filter (· ∈ B))
    (fun n => n ∈ A)
  have h1 : ((range N).filter (· ∈ B)).filter (fun n => n ∈ A) = (range N).filter (· ∈ A) := by
    rw [filter_filter]
    exact filter_congr fun n _ => ⟨fun h => h.2, fun h => ⟨hAB h, h⟩⟩
  have h2 : ((range N).filter (· ∈ B)).filter (fun n => n ∉ A) =
      (range N).filter (· ∈ B \ A) := by
    rw [filter_filter]
    exact filter_congr fun n _ => Iff.rfl
  rw [h1, h2] at h
  rw [← h, Nat.cast_add, add_sub_cancel_left]
  congr!

variable {f : ℝ≥0 → ℝ}

/-- The density clause forces `f 0 = 0`: no normalized gap is negative. -/
theorem gapDistribution_zero
    (hf : ∀ c : ℝ≥0, Set.HasDensity {n : ℕ | primeGap n / log n < c} (f c)) : f 0 = 0 := by
  have h := hf 0
  have hempty : {n : ℕ | (primeGap n : ℝ) / log n < ((0 : ℝ≥0) : ℝ)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, NNReal.coe_zero, Set.mem_empty_iff_false, iff_false, not_lt]
    exact _root_.Erdos5.normalizedGap_nonneg n
  rw [hempty] at h
  exact tendsto_nhds_unique h Set.HasDensity.empty

/-- The density clause forces `f` to be monotone. -/
theorem gapDistribution_monotone
    (hf : ∀ c : ℝ≥0, Set.HasDensity {n : ℕ | primeGap n / log n < c} (f c)) : Monotone f :=
  fun a b hab => Set.HasDensity.mono
    (fun n (hn : (primeGap n : ℝ) / log n < a) => hn.trans_le (by exact_mod_cast hab))
    (hf a) (hf b)

/-- Uniform tail bound: `1 - C / c ≤ f c ≤ 1` for every `c > 0`, with one `C > 0`. -/
theorem exists_gapDistribution_tail
    (hf : ∀ c : ℝ≥0, Set.HasDensity {n : ℕ | primeGap n / log n < c} (f c)) :
    ∃ C > (0 : ℝ), ∀ c : ℝ≥0, 0 < c → 1 - C / c ≤ f c ∧ f c ≤ 1 := by
  classical
  obtain ⟨C, hC, hcount⟩ := exists_eventually_card_le
  refine ⟨C, hC, fun c hc => ⟨?_, ?_⟩⟩
  · have hcr : (0 : ℝ) < c := by exact_mod_cast hc
    apply ge_of_tendsto (hf c)
    filter_upwards [hcount c hcr, eventually_gt_atTop 0] with N hN hN0
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [partialDensity_univ_eq, le_div_iff₀ hNr]
    set A : Set ℕ := {n : ℕ | (primeGap n : ℝ) / log n < c}
    have h := card_filter_add_card_filter_not (s := range N) (fun n => n ∈ A)
    have h2 : (range N).filter (fun n => n ∉ A) =
        (range N).filter (fun n => (c : ℝ) ≤ _root_.Erdos5.normalizedGap n) := by
      refine filter_congr fun n _ => ?_
      simp only [A, Set.mem_ofPred_eq, not_lt]
      rfl
    rw [h2, card_range] at h
    have hr : (((range N).filter (· ∈ A)).card : ℝ) +
        ((range N).filter (fun n => (c : ℝ) ≤ _root_.Erdos5.normalizedGap n)).card = N := by
      exact_mod_cast h
    nlinarith
  · exact le_of_tendsto' (hf c) fun N => Set.partialDensity_le_one _ _ _

/-- `f c → 1` as `c → ∞`. -/
theorem tendsto_gapDistribution_atTop
    (hf : ∀ c : ℝ≥0, Set.HasDensity {n : ℕ | primeGap n / log n < c} (f c)) :
    Tendsto f atTop (𝓝 1) := by
  obtain ⟨C, -, hb⟩ := exists_gapDistribution_tail hf
  have hcoe : Tendsto (fun c : ℝ≥0 => (c : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 tendsto_id
  have hlow : Tendsto (fun c : ℝ≥0 => 1 - C / (c : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hcoe.const_div_atTop C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc using (hb c hc).1
  · filter_upwards [eventually_gt_atTop 0] with c hc using (hb c hc).2

/-- If `f a < f b` then the gaps in `[a, b)` have positive density, so `[a, b]` contains a limit
point of the normalized prime gaps. -/
theorem exists_mem_limitPointSet_Icc_of_lt
    (hf : ∀ c : ℝ≥0, Set.HasDensity {n : ℕ | primeGap n / log n < c} (f c)) {a b : ℝ≥0}
    (hab : f a < f b) : ∃ x ∈ Set.Icc (a : ℝ) b, x ∈ _root_.Erdos5.limitPointSet := by
  have hle : a ≤ b := ((gapDistribution_monotone hf).reflect_lt hab).le
  have hsub : {n : ℕ | (primeGap n : ℝ) / log n < a} ⊆ {n : ℕ | (primeGap n : ℝ) / log n < b} :=
    fun n (hn : (primeGap n : ℝ) / log n < a) => hn.trans_le (by exact_mod_cast hle)
  have hD := hasDensity_diff hsub (hf a) (hf b)
  have hinf := Nat.infinite_of_hasDensity_pos hD (sub_ne_zero.2 hab.ne')
  have hfreq : ∃ᶠ n : ℕ in atTop, _root_.Erdos5.normalizedGap n ∈ Set.Icc (a : ℝ) b := by
    refine (Nat.frequently_atTop_iff_infinite.2 hinf).mono fun n hn => ?_
    obtain ⟨hnb, hna⟩ := hn
    exact ⟨not_lt.1 hna, (show _root_.Erdos5.normalizedGap n < b from hnb).le⟩
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc _ _) hfreq
  rw [closure_Icc] at hx
  exact ⟨x, hx, (_root_.Erdos5.mem_limitPointSet_iff x).2 ⟨φ, hφ, hlim⟩⟩

/-- **Erdős #5, conditional.** If the density clause of FC #234 holds with a strictly increasing
`f`, then every `C ≥ 0` is a limit point of the normalized prime gaps. -/
theorem erdos_5_of_strictMono
    (hf : ∀ c : ℝ≥0, Set.HasDensity {n : ℕ | primeGap n / log n < c} (f c))
    (hs : StrictMono f) : type_of% @_root_.Erdos5.erdos_5 := by
  rw [erdos_5_iff_limit_point_set, ← _root_.Erdos5.erdos_5_iff_limit_point_set]
  intro C hC
  refine isClosed_limitPointSet.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hlt : C.toNNReal < (C + ε / 2).toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (by positivity)).2 (by linarith)
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := exists_mem_limitPointSet_Icc_of_lt hf (hs hlt)
  rw [Real.coe_toNNReal _ hC] at hx1
  rw [Real.coe_toNNReal _ (by positivity)] at hx2
  refine ⟨x, hx, ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- The density clause of an FC #234 witness yields all of the above; continuity is not used. -/
theorem erdos_234_witness_properties (h : type_of% @Erdos234.erdos_234) :
    ∃ f : ℝ≥0 → ℝ, Continuous f ∧ f 0 = 0 ∧ Monotone f ∧ Tendsto f atTop (𝓝 1) ∧
      (StrictMono f → type_of% @_root_.Erdos5.erdos_5) := by
  obtain ⟨f, hc, hf⟩ := h
  exact ⟨f, hc, gapDistribution_zero hf, gapDistribution_monotone hf,
    tendsto_gapDistribution_atTop hf, erdos_5_of_strictMono hf⟩

end ErdosSwarm.Erdos5
