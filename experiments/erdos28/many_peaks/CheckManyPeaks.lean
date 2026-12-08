import ErdosSwarm

/-! Square-root peaks, moving exceptional targets, and sub-square-root pointwise growth. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Classical Pointwise Topology

example {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) ≤ 2 * X + K * Real.sqrt X →
        k ≤ ((range X).filter (fun s => c * Real.sqrt X < (sumRep A s : ℝ))).card :=
  exists_many_sumRep_peaks_of_first_moment_le hK k

-- The uniform conclusion also holds when the requested set of targets is empty.
example {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) ≤ 2 * X + K * Real.sqrt X →
        0 ≤ ((range X).filter (fun s => c * Real.sqrt X < (sumRep A s : ℝ))).card :=
  exists_many_sumRep_peaks_of_first_moment_le hK 0

-- At k = 2 extract two distinct targets at the same cutoff and common threshold.
example {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop, ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) ≤ 2 * X + K * Real.sqrt X →
        ∃ s t : ℕ, s ≠ t ∧ s < X ∧ t < X ∧
          c * Real.sqrt X < (sumRep A s : ℝ) ∧ c * Real.sqrt X < (sumRep A t : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_many_sumRep_peaks_of_first_moment_le hK 2
  refine ⟨c, hc, fun A hA => ?_⟩
  filter_upwards [h A hA] with X hX hM
  obtain ⟨s, t, hs, ht, hne⟩ := one_lt_card_iff.mp (hX hM)
  obtain ⟨hsX, hsrep⟩ := mem_filter.mp hs
  obtain ⟨htX, htrep⟩ := mem_filter.mp ht
  exact ⟨s, t, hne, mem_range.mp hsX, mem_range.mp htX, hsrep, htrep⟩

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite)

example (E : ℕ → Finset ℕ) {k : ℕ} (hsize : ∀ᶠ X : ℕ in atTop, (E X).card ≤ k)
    (hmax : Tendsto (fun X : ℕ => (((range X \ E X).sup (sumRep A) : ℕ) : ℝ) / Real.sqrt X)
      atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) - 2 * X) / Real.sqrt X)
      atTop atTop :=
  tendsto_first_moment_excess_of_trimmed_peaks A hA E hsize hmax

-- The erased target can be chosen afresh at every cutoff.
example (e : ℕ → ℕ)
    (hmax : Tendsto (fun X : ℕ => (((range X \ {e X}).sup (sumRep A) : ℕ) : ℝ) / Real.sqrt X)
      atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) - 2 * X) / Real.sqrt X)
      atTop atTop :=
  tendsto_first_moment_excess_of_trimmed_peaks A hA (fun X => {e X}) (k := 1) (by simp) hmax

example (hr : Tendsto (fun s : ℕ => (sumRep A s : ℝ) / Real.sqrt s) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) - 2 * X) / Real.sqrt X)
      atTop atTop :=
  tendsto_first_moment_excess_of_sumRep_div_sqrt A hA hr

#print axioms exists_many_sumRep_peaks_of_first_moment_le
#print axioms tendsto_first_moment_excess_of_trimmed_peaks
#print axioms tendsto_first_moment_excess_of_sumRep_div_sqrt
