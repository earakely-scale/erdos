import ErdosSwarm

/-! # Theorem 2 for every largest digit level and a maximizing choice -/

namespace CheckPoissonDigitLevel

open Filter ErdosSwarm.Erdos530DigitLevel

-- The dimension threshold precedes the choice among tied levels.
example : ∀ᶠ r : ℕ in atTop, ∀ t : ℕ, (∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) →
    ∃ S ⊆ digitLevel r t, IsSidon (S : Set ℕ) ∧
      (63 / 100 : ℝ) * Real.sqrt (augmentedDigitLevel r t).card < S.card :=
  eventually_exists_sidon_subset_of_max_digitLevel_63_div_100

-- Choose a largest level and exhibit a Sidon subset inside the original level.
example : ∀ᶠ r : ℕ in atTop, ∃ t ≤ 49 * r, (∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) ∧
    ∃ S ⊆ digitLevel r t, IsSidon (S : Set ℕ) ∧
      (63 / 100 : ℝ) * Real.sqrt (augmentedDigitLevel r t).card < S.card := by
  filter_upwards [eventually_exists_sidon_subset_of_max_digitLevel_63_div_100] with r hr
  obtain ⟨t, ht, hmax, _⟩ := exists_max_digitLevel r
  exact ⟨t, ht, hmax, hr t hmax⟩

#print axioms ErdosSwarm.Erdos530DigitLevel.eventually_exists_sidon_subset_of_max_digitLevel_63_div_100

end CheckPoissonDigitLevel
