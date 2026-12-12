import ErdosSwarm

/-! Checks for power savings in both tails of the digit representation counts. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

private abbrev tails (A : Set ℕ) (τ ε : ℝ) : Set ℕ :=
  {n : ℕ | (sumRep A n : ℝ) ≤ (n : ℝ) ^ (τ - ε) ∨ (n : ℝ) ^ (τ + ε) ≤ (sumRep A n : ℝ)}

-- The same constant and saving work for every prefix length.
example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      ((tails (digitFamily q D) (digitLogExponent q D) ε ∩ Set.Iio N).ncard : ℝ) ≤
        C * (N : ℝ) ^ (1 - δ) :=
  ncard_digitFamily_representation_tails_le hq hD hcover hε

-- In radix nineteen there are carries, and the exponent of N is strictly between zero and one.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      ((tails (digitFamily 19 digits19) (digitLogExponent 19 digits19) ε ∩ Set.Iio N).ncard : ℝ) ≤
        C * (N : ℝ) ^ γ := by
  obtain ⟨C, hC, δ, ⟨hδ, hδ'⟩, hN⟩ :=
    ncard_digitFamily_representation_tails_le (by decide) digits19_subset digits19_cover hε
  exact ⟨C, hC, 1 - δ, ⟨by linarith, by linarith⟩, hN⟩

-- The ternary alphabet has ordinary digit counts 1, 2, 1 and no carries.
private theorem ternary_exponent : digitLogExponent 3 {0, 1} = Real.log 2 / (3 * Real.log 3) := by
  rw [digitLogExponent_eq_of_noCarry (by decide) (by decide) (by decide) (by decide)]
  have hcounts : ∀ r < 3, cnt ({0, 1} : Finset ℕ) r = if r = 1 then 2 else 1 := by decide
  simp only [← cnt_eq_sumRep, sum_range_succ, sum_range_zero]
  norm_num [hcounts]

example {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      ((tails (digitFamily 3 {0, 1}) (Real.log 2 / (3 * Real.log 3)) ε ∩ Set.Iio N).ncard : ℝ) ≤
        C * (N : ℝ) ^ (1 - δ) := by
  rw [← ternary_exponent]
  exact ncard_digitFamily_representation_tails_le (by decide) (by decide) (by decide) hε

private theorem ncard_at_one {A : Set ℕ} {τ ε : ℝ} (hβ : 0 < τ + ε) :
    (tails A τ ε ∩ Set.Iio 1).ncard = 1 := by
  have hzero : 0 ∈ tails A τ ε := Or.inr (by rw [Nat.cast_zero, Real.zero_rpow hβ.ne']; positivity)
  have hone : tails A τ ε ∩ Set.Iio 1 = {0} := by
    ext n
    constructor
    · rintro ⟨_, hn⟩
      exact Set.mem_singleton_iff.mpr (Nat.lt_one_iff.mp hn)
    · rintro rfl
      exact ⟨hzero, by decide⟩
  rw [hone, Set.ncard_singleton]

-- At tolerance one the lower exponent is negative for digits19. At N = 1 the upper tail
-- includes zero, so the prefix count is exactly one and the uniform constant is at least one.
example : digitLogExponent 19 digits19 - 1 < 0 ∧
    ∃ C ≥ (1 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, 1 ≤ N →
      ((tails (digitFamily 19 digits19) (digitLogExponent 19 digits19) 1 ∩ Set.Iio N).ncard : ℝ) ≤
        C * (N : ℝ) ^ (1 - δ) := by
  refine ⟨by linarith [digits19_digitLogExponent_lt_one_third], ?_⟩
  obtain ⟨C, _, δ, hδ, hN⟩ :=
    ncard_digitFamily_representation_tails_le (by decide) digits19_subset digits19_cover
      (ε := 1) zero_lt_one
  have hβ : 0 < digitLogExponent 19 digits19 + 1 :=
    add_pos (digitLogExponent_pos (by decide) digits19_subset digits19_cover) zero_lt_one
  have hfirst := hN 1 le_rfl
  change ((tails (digitFamily 19 digits19) (digitLogExponent 19 digits19) 1 ∩ Set.Iio 1).ncard : ℝ) ≤ _
    at hfirst
  rw [ncard_at_one hβ] at hfirst
  exact ⟨C, by simpa only [Nat.cast_one, Real.one_rpow, mul_one] using hfirst, δ, hδ, hN⟩

/-- info: 'ErdosSwarm.Erdos28Windows.ncard_digitFamily_representation_tails_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ncard_digitFamily_representation_tails_le

/-- info: 'ErdosSwarm.Erdos28Windows.exists_radix_prefix_bound_of_shell_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_radix_prefix_bound_of_shell_bound
