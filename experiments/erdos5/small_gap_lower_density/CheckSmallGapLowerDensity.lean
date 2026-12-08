import ErdosSwarm

/-!
# Fixture: normalized prime gaps in `(0,1)` have positive lower density (Erdős #5)

Restates the unconditional results of `ErdosSwarm.Erdos5SmallGapLowerDensity` with the
Formal Conjectures `Set.partialDensity` / `Set.lowerDensity` and `Erdos5.normalizedGap`,
gives the same bound as a literal `Finset.range` count divided by `N`, and derives that
infinitely many normalized gaps lie in `(0,1)`.
-/

open Filter

/-- (1) Main theorem, in the pinned partial-density notation. -/
example : ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    θ ≤ {n : ℕ | Erdos5.normalizedGap n ∈ Set.Ioo 0 1}.partialDensity Set.univ N :=
  ErdosSwarm.Erdos5.exists_pos_eventually_le_partialDensity_smallGap

open scoped Classical in
/-- (2) The same bound as a literal `Finset.range` count divided by `N`. -/
example : ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    θ ≤ (((Finset.range N).filter fun n => Erdos5.normalizedGap n ∈ Set.Ioo 0 1).card : ℝ) / N := by
  obtain ⟨θ, hθ, h⟩ := ErdosSwarm.Erdos5.exists_pos_eventually_le_partialDensity_smallGap
  refine ⟨θ, hθ, h.mono fun N hN => ?_⟩
  rw [ErdosSwarm.Erdos5.partialDensity_univ_eq] at hN
  convert hN using 5
  exact Iff.rfl

open scoped Classical in
/-- (3) The equivalent eventual linear lower bound on the literal count. -/
example : ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, θ * N <
    (((Finset.range N).filter fun n => Erdos5.normalizedGap n ∈ Set.Ioo 0 1).card : ℝ) :=
  ErdosSwarm.Erdos5.exists_pos_eventually_mul_lt_card_smallGap

/-- (4) Positive lower natural density. -/
example : 0 < {n : ℕ | Erdos5.normalizedGap n ∈ Set.Ioo 0 1}.lowerDensity Set.univ :=
  ErdosSwarm.Erdos5.lowerDensity_smallGap_pos

/-- (5) The window form used in the proof. -/
example : ∃ q > (0 : ℝ), ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
    q ≤ {n : ℕ | Erdos5.normalizedGap n ∈ Set.Ioo 0 1}.partialDensity Set.univ N :=
  ErdosSwarm.Erdos5.exists_mul_window_le_partialDensity_smallGap

open scoped Classical in
/-- (6) Consequence: infinitely many normalized gaps lie in `(0,1)`. A finite set would keep
the literal count below a constant, against the linear lower bound (3). -/
theorem frequently_normalizedGap_mem_Ioo_zero_one :
    ∃ᶠ n : ℕ in atTop, Erdos5.normalizedGap n ∈ Set.Ioo 0 1 := by
  obtain ⟨θ, hθ, h⟩ := ErdosSwarm.Erdos5.exists_pos_eventually_mul_lt_card_smallGap
  rw [Nat.frequently_atTop_iff_infinite]
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨N, hN, hNM⟩ := (h.and (eventually_gt_atTop ⌈((M : ℝ) + 1) / θ⌉₊)).exists
  have hcard : ((Finset.range N).filter fun n => Erdos5.normalizedGap n ∈ Set.Ioo 0 1).card ≤
      M + 1 := by
    calc _ ≤ (Finset.range (M + 1)).card := by
          refine Finset.card_le_card fun n hn => ?_
          rw [Finset.mem_filter] at hn
          have : n ≤ M := hM hn.2
          rw [Finset.mem_range]
          omega
      _ = M + 1 := Finset.card_range _
  have hcard' : (((Finset.range N).filter fun n => Erdos5.normalizedGap n ∈ Set.Ioo 0 1).card :
      ℝ) ≤ M + 1 := by exact_mod_cast hcard
  have hN' : ((M : ℝ) + 1) / θ < N :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hNM)
  rw [div_lt_iff₀ hθ] at hN'
  linarith

/-- (6') The same as an infinite set. -/
example : {n : ℕ | Erdos5.normalizedGap n ∈ Set.Ioo 0 1}.Infinite :=
  Nat.frequently_atTop_iff_infinite.mp frequently_normalizedGap_mem_Ioo_zero_one

#print axioms ErdosSwarm.Erdos5.exists_mul_window_le_partialDensity_smallGap
#print axioms ErdosSwarm.Erdos5.exists_pos_eventually_le_partialDensity_smallGap
#print axioms ErdosSwarm.Erdos5.exists_pos_eventually_mul_lt_card_smallGap
#print axioms ErdosSwarm.Erdos5.lowerDensity_smallGap_pos
#print axioms frequently_normalizedGap_mem_Ioo_zero_one
