import ErdosSwarm.Erdos530Gap93.Bernoulli
import ErdosSwarm.Erdos530Gap93.Final93
import Mathlib.Probability.ProductMeasure

/-!
# Large Sidon subsets in prefixes of a single random set

Use one infinite sequence of independent deletion bits for every interval `[1,M]`.
The restriction to each interval has the finite law used in the 93/100 bound.
A union bound over all lengths from `L` costs at most
`exp (-√L / (2 · 10^10)) / L`, for `L ≥ 2^332`.
Consequently almost every sequence avoids every sufficiently late Sidon target.

The fourth term of the exponential series bounds half the finite tail by `1/M`.
The remaining factor is at most `exp (-√L / (2 · 10^10))` for every `M ≥ L`.
Summing the weights `1 / (M(M+1))` then gives `1/L`.
The finite estimate uses the container method of Phal and Gemini and the 93/100 row
in §6 of `experiments/erdos530/upper-slope2/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530Gap93

open Filter Finset MeasureTheory ProbabilityTheory ErdosSwarm.Erdos530Gap
open scoped Topology

noncomputable section

/-- Independent bits indexed by the natural numbers, with deletion marked by `true`. -/
def infiniteDeletionLaw (p : unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => bernoulliMeasure true false p

instance (p : unitInterval) : IsProbabilityMeasure (infiniteDeletionLaw p) := by
  unfold infiniteDeletionLaw
  infer_instance

/-- Restriction to any finite set gives precisely its finite deletion law. -/
theorem infiniteDeletionLaw_map_restrict (p : unitInterval) (Ω : Finset ℕ) :
    (infiniteDeletionLaw p).map (fun ω : ℕ → Bool => Ω.restrict ω) = deletionLaw Ω p :=
  Measure.infinitePi_map_restrict _

/-- The survivors in the prefix `[1,M]` of the same infinite mask. -/
def prefixSurvivors (M : ℕ) (ω : ℕ → Bool) : Finset ℕ :=
  survivors M ((host M).restrict ω)

/-- The prefix consists of exactly the sites of the interval whose deletion bit is false. -/
theorem prefixSurvivors_eq_filter (M : ℕ) (ω : ℕ → Bool) :
    prefixSurvivors M ω = (host M).filter fun i => ω i = false := by
  ext i
  refine Finset.mem_sdiff.trans ((and_congr_right ?_).trans Finset.mem_filter.symm)
  intro hi
  have hd := ErdosSwarm.Erdos530Gap78.mem_deleted_iff ((host M).restrict ω) ⟨i, hi⟩
  change i ∈ deleted (host M) ((host M).restrict ω) ↔ ω i = true at hd
  simp [hd]

/-- The finite 93/100 probability estimate on the common infinite sample space. -/
theorem prefix_target_prob_lt {M : ℕ} (hM : 2 ^ 332 ≤ M) :
    (infiniteDeletionLaw delta).real {ω | containsSidon (prefixSurvivors M ω) (target M)} <
      Real.exp (-Real.sqrt M / 10 ^ 10) / ((M : ℝ) + 1) := by
  have hm : LargeHost M := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hM
  change (infiniteDeletionLaw delta).real ((host M).restrict ⁻¹'
    {ω | containsSidon (survivors M ω) (target M)}) < _
  rw [← map_measureReal_apply (measurable_restrict _) (Set.toFinite _).measurableSet,
    infiniteDeletionLaw_map_restrict]
  apply (lt_div_iff₀ (by positivity)).mpr
  simpa only [mul_comm] using large_event_exp_of_edge_rows Final93.edge_rows hm

private theorem exp_half_ge_nat {M : ℕ} (hM : 2 ^ 332 ≤ M) :
    (M : ℝ) ≤ Real.exp (Real.sqrt M / (2 * 10 ^ 10)) := by
  have hsize : (24 * (2 * 10 ^ 10) ^ 4 : ℝ) ≤ M := calc
    (24 * (2 * 10 ^ 10) ^ 4 : ℝ) ≤ (2 : ℝ) ^ 332 := by
      rw [show 332 = 166 * 2 from rfl, pow_mul]
      norm_num
    _ ≤ (M : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hM
  have hsquare : Real.sqrt M ^ 4 = (M : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Nat.cast_nonneg M)]
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 4)
  rw [div_pow, hsquare]
  norm_num [Nat.factorial]
  nlinarith only [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) M)]

/-- A summand of the prefix union bound, written as a telescoping difference. -/
private theorem prefix_target_prob_le_sub {L M : ℕ} (hL : 2 ^ 332 ≤ L) (hLM : L ≤ M) :
    let c := Real.exp (-Real.sqrt L / (2 * 10 ^ 10))
    (infiniteDeletionLaw delta).real {ω | containsSidon (prefixSurvivors M ω) (target M)} ≤
      c / M - c / ((M : ℝ) + 1) := by
  intro c
  have hM := hL.trans hLM
  have hpos : (0 : ℝ) < M := Nat.cast_pos.mpr ((by positivity : 0 < (2 : ℕ) ^ 332).trans_le hM)
  have hexp : Real.exp (-Real.sqrt M / (2 * 10 ^ 10)) ≤ 1 / (M : ℝ) := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos (exp_half_ge_nat hM)
  have hmono : Real.exp (-Real.sqrt M / (2 * 10 ^ 10)) ≤ c := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (Real.sqrt_le_sqrt (Nat.cast_le.mpr hLM))
  refine (prefix_target_prob_lt hM).le.trans ?_
  calc
    Real.exp (-Real.sqrt M / 10 ^ 10) / ((M : ℝ) + 1) =
        (Real.exp (-Real.sqrt M / (2 * 10 ^ 10)) *
          Real.exp (-Real.sqrt M / (2 * 10 ^ 10))) / ((M : ℝ) + 1) := by
            rw [← Real.exp_add]
            congr 2
            ring
    _ ≤ (c * (1 / (M : ℝ))) / ((M : ℝ) + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul hmono hexp (Real.exp_pos _).le (Real.exp_pos _).le)
        (by positivity)
    _ = c / M - c / ((M : ℝ) + 1) := by
      field_simp
      ring

/-- Probability that at least one prefix of length `M ≥ L` contains its Sidon target. -/
theorem prefix_target_tail_le {L : ℕ} (hL : 2 ^ 332 ≤ L) :
    (infiniteDeletionLaw delta).real
      {ω | ∃ M ≥ L, containsSidon (prefixSurvivors M ω) (target M)} ≤
        Real.exp (-Real.sqrt L / (2 * 10 ^ 10)) / L := by
  let μ := infiniteDeletionLaw delta
  let E (M : ℕ) := {ω | containsSidon (prefixSurvivors M ω) (target M)}
  let c := Real.exp (-Real.sqrt L / (2 * 10 ^ 10))
  have hunion : {ω | ∃ M ≥ L, ω ∈ E M} = ⋃ n : ℕ, E (L + n) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨M, hM, hω⟩ => ⟨M - L, by rwa [Nat.add_sub_of_le hM]⟩,
      fun ⟨n, hω⟩ => ⟨L + n, Nat.le_add_right _ _, hω⟩⟩
  have hsum (n : ℕ) : ∑ j ∈ range n, μ.real (E (L + j)) ≤
      c / L - c / ((L : ℝ) + n) := by
    calc
      _ ≤ ∑ j ∈ range n, (c / ((L : ℝ) + j) - c / ((L : ℝ) + (j + 1 : ℕ))) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          prefix_target_prob_le_sub hL (Nat.le_add_right L j)
      _ = _ := by
        simpa only [Nat.cast_zero, add_zero] using sum_range_sub' (fun j : ℕ => c / (L + (j : ℝ))) n
  change (μ {ω | ∃ M ≥ L, ω ∈ E M}).toReal ≤ c / L
  rw [hunion]
  apply ENNReal.toReal_le_of_le_ofReal (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg L))
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
  calc
    ∑ j ∈ range n, μ (E (L + j)) =
        ENNReal.ofReal (∑ j ∈ range n, μ.real (E (L + j))) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
          exact Finset.sum_congr rfl fun j _ => (ofReal_measureReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal (c / L) := by
      apply ENNReal.ofReal_le_ofReal
      exact (hsum n).trans (sub_le_self _ (div_nonneg (Real.exp_pos _).le (by positivity)))

/-- Almost surely, all sufficiently large prefixes avoid their respective Sidon targets. -/
theorem ae_eventually_no_target :
    ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ᶠ M : ℕ in atTop,
      ¬containsSidon (prefixSurvivors M ω) (target M) := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop (2 ^ 332 : ℕ)] with L hL
  refine (measureReal_mono (μ := infiniteDeletionLaw delta) (s₂ := {ω | ∃ M ≥ L,
    containsSidon (prefixSurvivors M ω) (target M)}) ?_).trans ((prefix_target_tail_le hL).trans ?_)
  · intro ω hω
    by_contra h
    exact hω (eventually_atTop.2 ⟨L, fun M hLM hM => h ⟨M, hLM, hM⟩⟩)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.sqrt_nonneg _)) (by positivity))

end

end ErdosSwarm.Erdos530Gap93
