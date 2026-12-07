import ErdosSwarm

/-! Root-import checks for the polynomial family of planar distance minimizers. -/

open ErdosSwarm.Erdos91 EuclideanGeometry Filter

example (d : ℕ) :
    {n : ℕ | ∃ F : Finset (Finset ℝ²), n ^ d ≤ F.card ∧ (∀ A ∈ F, Erdos91.IsOptimal A n) ∧
      (F : Set (Finset ℝ²)).Pairwise (fun A B => ¬Erdos91.DilationEquivSimilar A B)}.HasDensity 1 :=
  hasDensity_many_minimizers d

example :
    {n : ℕ | ∃ F : Finset (Finset ℝ²), n ^ 2 ≤ F.card ∧ (∀ A ∈ F, Erdos91.IsOptimal A n) ∧
      (F : Set (Finset ℝ²)).Pairwise (fun A B => ¬Erdos91.DilationEquivSimilar A B)}.HasDensity 1 :=
  hasDensity_many_minimizers 2

-- For n ≥ 2 the linear bound supplies two distinct representatives.
example : {n : ℕ | ¬Erdos91.UniqueMinimizer n}.HasDensity 1 := by
  apply hasDensity_one_of_eventually_imp (hasDensity_many_minimizers 1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rintro ⟨F, hsize, hopt, hpair⟩ hu
  have htwo : 1 < F.card := hn.trans (by simpa only [pow_one] using hsize)
  obtain ⟨A, B, hA, hB, hne⟩ := Finset.one_lt_card_iff.mp htwo
  exact hpair hA hB hne (hu A B (hopt A hA) (hopt B hB))

#print axioms hasDensity_one_plateau
#print axioms hasDensity_many_minimizers
