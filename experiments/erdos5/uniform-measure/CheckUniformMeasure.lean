import ErdosSwarm

/-! # Checking the uniform finite-interval measure bound for Erdős #5 -/

open ErdosSwarm.Erdos5 MeasureTheory Set

example {S : Set ℝ} {k : ℕ} (hk : 0 < k)
    (h : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ S) (T : ℝ) (_hT : 0 < T) :
    ENNReal.ofReal (T / k) ≤ volume (S ∩ Icc 0 T) :=
  ofReal_div_le_volume_of_finite_differences hk h T

example : (type_of% @_root_.Erdos5.erdos_5.variants.merikoski) →
    (type_of% @_root_.Erdos5.erdos_5.variants.merikoski_measure) :=
  merikoski_measure_of_merikoski

example (h : ∀ β : Fin 4 → ℝ, Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ _root_.Erdos5.limitPointSet) (T : ℝ) (hT : 0 < T) :
    ENNReal.ofReal (T / 3) ≤ volume (_root_.Erdos5.limitPointSet ∩ Icc 0 T) :=
  merikoski_measure_of_merikoski h T hT

-- If the endpoints are at most two apart, one of the two adjacent gaps is at most one.
private theorem three_point_difference (β : Fin 3 → ℝ) (hβ : Monotone β) :
    ∃ i j, i < j ∧ β j - β i ∈ Icc 0 1 ∪ Ioi 2 := by
  by_cases h02 : 2 < β 2 - β 0
  · exact ⟨0, 2, by decide, Or.inr h02⟩
  by_cases h01 : β 1 - β 0 ≤ 1
  · exact ⟨0, 1, by decide, Or.inl ⟨sub_nonneg.mpr (hβ (by decide)), h01⟩⟩
  exact ⟨1, 2, by decide, Or.inl ⟨sub_nonneg.mpr (hβ (by decide)), by linarith⟩⟩

-- At k = T = 2 the example attains the lower bound.
example : volume ((Icc (0 : ℝ) 1 ∪ Ioi 2) ∩ Icc 0 2) = 1 := by
  apply le_antisymm
  · calc
      volume ((Icc (0 : ℝ) 1 ∪ Ioi 2) ∩ Icc 0 2) ≤ volume (Icc (0 : ℝ) 1) := by
        apply measure_mono
        rintro x ⟨hx | hx, hxT⟩
        · exact hx
        · exact (hxT.2.not_gt hx).elim
      _ = 1 := by norm_num [Real.volume_Icc]
  · have h := ofReal_div_le_volume_of_finite_differences (k := 2) (by decide)
      (fun β _ hβ => three_point_difference β hβ) 2
    simpa using h

#print axioms ErdosSwarm.Erdos5.ofReal_div_le_volume_of_finite_differences
#print axioms ErdosSwarm.Erdos5.merikoski_measure_of_merikoski
