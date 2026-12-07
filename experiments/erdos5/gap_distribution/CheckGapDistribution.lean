import ErdosSwarm

/-!
# Fixture: properties of a candidate gap distribution (Erdős #5, #234)

`f : ℝ≥0 → ℝ` is any function satisfying the density clause of FC `Erdos234.erdos_234`.
The clause is always an explicit hypothesis; no existence of such `f` is assumed.
-/

open Real Filter Topology
open scoped NNReal

/-- The hypothesis used below is literally the density clause of FC #234. -/
example : (type_of% @Erdos234.erdos_234) = ∃ f : ℝ≥0 → ℝ, Continuous f ∧
    ∀ c : ℝ≥0, Set.HasDensity {n : ℕ | primeGap n / log n < c} (f c) := rfl

section

variable {f : ℝ≥0 → ℝ}
  (hf : ∀ c : ℝ≥0, Set.HasDensity {n : ℕ | primeGap n / log n < c} (f c))
include hf

/-- Boundary `c = 0`: the defining set is empty and `f 0 = 0`. -/
example : {n : ℕ | (primeGap n : ℝ) / log n < ((0 : ℝ≥0) : ℝ)} = ∅ ∧ f 0 = 0 := by
  refine ⟨?_, ErdosSwarm.Erdos5.gapDistribution_zero hf⟩
  ext n
  simp only [Set.mem_ofPred_eq, NNReal.coe_zero, Set.mem_empty_iff_false, iff_false, not_lt]
  exact _root_.Erdos5.normalizedGap_nonneg n

/-- Boundary `c = 0`: the tail bound must exclude `c = 0`, since `C / 0 = 0` in Lean and
`1 ≤ f 0` would contradict `f 0 = 0`. -/
example (C : ℝ) : ¬ 1 - C / ((0 : ℝ≥0) : ℝ) ≤ f 0 := by
  rw [ErdosSwarm.Erdos5.gapDistribution_zero hf]
  simp

example : Monotone f := ErdosSwarm.Erdos5.gapDistribution_monotone hf

example : ∃ C > (0 : ℝ), ∀ c : ℝ≥0, 0 < c → 1 - C / c ≤ f c ∧ f c ≤ 1 :=
  ErdosSwarm.Erdos5.exists_gapDistribution_tail hf

example : Tendsto f atTop (𝓝 1) := ErdosSwarm.Erdos5.tendsto_gapDistribution_atTop hf

/-- The interval implication at the concrete thresholds `1` and `2`. -/
example (h : f 1 < f 2) : ∃ x ∈ Set.Icc (1 : ℝ) 2, x ∈ _root_.Erdos5.limitPointSet := by
  simpa using ErdosSwarm.Erdos5.exists_mem_limitPointSet_Icc_of_lt hf h

/-- Combining `f 0 = 0`, `f → 1` and the interval implication from `0` to a large threshold. -/
example : ∃ c : ℝ≥0, ∃ x ∈ Set.Icc (0 : ℝ) c, x ∈ _root_.Erdos5.limitPointSet := by
  obtain ⟨c, hc⟩ := ((ErdosSwarm.Erdos5.tendsto_gapDistribution_atTop hf).eventually
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  refine ⟨c, ?_⟩
  have h0 : f 0 < f c := by rw [ErdosSwarm.Erdos5.gapDistribution_zero hf]; exact hc
  simpa using ErdosSwarm.Erdos5.exists_mem_limitPointSet_Icc_of_lt hf h0

/-- Conditional main statement: strict increase gives the literal FC `erdos_5`. -/
example (hs : StrictMono f) : type_of% @_root_.Erdos5.erdos_5 :=
  ErdosSwarm.Erdos5.erdos_5_of_strictMono hf hs

/-- The same conclusion spelled out. -/
example (hs : StrictMono f) : ∀ C : ℝ, 0 ≤ C → ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun i => _root_.Erdos5.normalizedGap (n i)) atTop (𝓝 C) :=
  ErdosSwarm.Erdos5.erdos_5_of_strictMono hf hs

end

/-- An FC #234 witness has all the properties above. -/
example (h : type_of% @Erdos234.erdos_234) :
    ∃ f : ℝ≥0 → ℝ, Continuous f ∧ f 0 = 0 ∧ Monotone f ∧ Tendsto f atTop (𝓝 1) ∧
      (StrictMono f → type_of% @_root_.Erdos5.erdos_5) :=
  ErdosSwarm.Erdos5.erdos_234_witness_properties h

/-- Continuity, `f 0 = 0`, monotonicity and `f → 1` do not give strict increase:
`c ↦ min c 1` has all four properties and is constant on `[1, ∞)`. -/
example : Continuous (fun c : ℝ≥0 => min (c : ℝ) 1) ∧ (fun c : ℝ≥0 => min (c : ℝ) 1) 0 = 0 ∧
    Monotone (fun c : ℝ≥0 => min (c : ℝ) 1) ∧
    Tendsto (fun c : ℝ≥0 => min (c : ℝ) 1) atTop (𝓝 1) ∧
    ¬ StrictMono (fun c : ℝ≥0 => min (c : ℝ) 1) := by
  refine ⟨by fun_prop, by simp, fun a b hab => min_le_min_right _ (by exact_mod_cast hab), ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with c hc
    exact (min_eq_right (by exact_mod_cast hc)).symm
  · intro hs
    have := hs (show (1 : ℝ≥0) < 2 by norm_num)
    norm_num at this

#print axioms ErdosSwarm.Erdos5.hasDensity_diff
#print axioms ErdosSwarm.Erdos5.gapDistribution_zero
#print axioms ErdosSwarm.Erdos5.gapDistribution_monotone
#print axioms ErdosSwarm.Erdos5.exists_gapDistribution_tail
#print axioms ErdosSwarm.Erdos5.tendsto_gapDistribution_atTop
#print axioms ErdosSwarm.Erdos5.exists_mem_limitPointSet_Icc_of_lt
#print axioms ErdosSwarm.Erdos5.erdos_5_of_strictMono
#print axioms ErdosSwarm.Erdos5.erdos_234_witness_properties
