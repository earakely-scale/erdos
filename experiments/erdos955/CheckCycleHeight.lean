import ErdosSwarm

/-! Root-import checks for uniform aliquot escape and the height of a periodic orbit. -/

namespace CheckCycleHeight

open ErdosSwarm.Erdos955 Filter
open _root_.Erdos955 (s)

example (g : ℕ → ℝ) (hg : ∀ c > (1 : ℝ), ∀ᶠ k : ℕ in atTop, g k ≤ c ^ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ P : Set ℕ, Set.MapsTo s P P → Set.InjOn s P →
      {n ∈ P | (s^[k] n : ℝ) ≤ g k * n}.upperDensity < ε :=
  uniform_upperDensity_aliquot_escape_of_injOn g hg hε

example (n : ℕ) : aliquotCycleHeight n =
    (Finset.range (Function.minimalPeriod s n)).sup (fun j => s^[j] n) := rfl

example {n : ℕ} (hn : n ∈ Function.periodicPts s) (C : ℝ) :
    (aliquotCycleHeight n : ℝ) ≤ C * n ↔ ∀ j : ℕ, (s^[j] n : ℝ) ≤ C * n :=
  aliquotCycleHeight_le_iff hn C

private abbrev boundedCycle (C : ℝ) : Set ℕ :=
  {n ∈ Function.periodicPts s | (aliquotCycleHeight n : ℝ) ≤ C * n}

example (C : ℝ) : (boundedCycle C).HasDensity 0 :=
  hasDensity_zero_bounded_aliquotCycleHeight C

example (C : ℝ) : aliquotCycleHeight 0 = 0 ∧ 0 ∈ boundedCycle C := by
  have hfix : s 0 = 0 := by decide
  have hper := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
  have hheight : aliquotCycleHeight 0 = 0 := by simp [aliquotCycleHeight, hper]
  exact ⟨hheight, ⟨1, Nat.one_pos, hfix⟩, by simp [hheight]⟩

private theorem amicable : s 220 = 284 ∧ s 284 = 220 := by decide +kernel

private theorem two_cycle {a b : ℕ} (hab : s a = b) (hba : s b = a) (hne : a ≠ b) :
    a ∈ Function.periodicPts s ∧ aliquotCycleHeight a = max a b := by
  have hreturn : Function.IsPeriodicPt s 2 a := by
    change s (s a) = a
    rw [hab, hba]
  have hperiod : Function.minimalPeriod s a = 2 :=
    Function.minimalPeriod_eq_prime hreturn (show s a ≠ a by simpa only [hab] using hne.symm)
  refine ⟨⟨2, by decide, hreturn⟩, ?_⟩
  simp [aliquotCycleHeight, hperiod, show Finset.range 2 = {0, 1} by decide, hab]

-- Both starts give the same maximum. The bound uses the chosen start as its denominator.
example : aliquotCycleHeight 220 = 284 ∧ aliquotCycleHeight 284 = 284 ∧
    284 ∈ boundedCycle 1 ∧ 220 ∉ boundedCycle 1 ∧
    (aliquotCycleHeight 220 : ℝ) = (71 / 55 : ℝ) * 220 ∧ 220 ∈ boundedCycle (71 / 55) := by
  obtain ⟨hp220, h220⟩ := two_cycle amicable.1 amicable.2 (by decide)
  obtain ⟨hp284, h284⟩ := two_cycle amicable.2 amicable.1 (by decide)
  norm_num [h220, h284, boundedCycle, hp220, hp284]

#print axioms uniform_upperDensity_aliquot_escape_of_injOn
#print axioms aliquotCycleHeight
#print axioms aliquotCycleHeight_le_iff
#print axioms hasDensity_zero_bounded_aliquotCycleHeight

end CheckCycleHeight
