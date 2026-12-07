import ErdosSwarm

/-! Root-import checks for the initial-interval implication in Erdős #5. -/

open ErdosSwarm.Erdos5 Set

example {S : Set ℝ} (hS : IsClosed S)
    (hmiss : ∀ ε > (0 : ℝ), ∃ x ∈ Ioo 0 ε, x ∉ S) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ β : Fin n → ℝ, StrictMono β ∧ (∀ i, β i ∈ Ioo 0 L ∧ β i ∉ S) ∧
      ∀ i j, i < j → β j - β i ∉ S :=
  exists_avoiding_tuple_of_small_omissions hS hmiss n hL

example {S : Set ℝ} {k : ℕ} (hS : IsClosed S)
    (h : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ S) :
    ∃ c > (0 : ℝ), Icc 0 c ⊆ S :=
  initial_interval_of_finite_differences hS h

example : (type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) →
    (type_of% @_root_.Erdos5.erdos_5.variants.pintz) :=
  pintz_of_banks_freiberg_maynard

example : (type_of% @_root_.Erdos5.erdos_5.variants.merikoski) →
    (type_of% @_root_.Erdos5.erdos_5.variants.pintz) :=
  pintz_of_merikoski

example (h : ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ _root_.Erdos5.limitPointSet) :
    ∃ c > (0 : ℝ), Icc 0 c ⊆ _root_.Erdos5.limitPointSet :=
  pintz_of_banks_freiberg_maynard h

example (h : ∀ β : Fin 4 → ℝ, Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ _root_.Erdos5.limitPointSet) :
    ∃ c > (0 : ℝ), Icc 0 c ⊆ _root_.Erdos5.limitPointSet :=
  pintz_of_merikoski h

-- Two successive differences in (1,2) have sum greater than two.
private def closedExample : Set ℝ := Icc 0 1 ∪ Ici 2

example : (∃ c > (0 : ℝ), Icc 0 c ⊆ closedExample) ∧ (3 / 2 : ℝ) ∉ closedExample := by
  refine ⟨initial_interval_of_finite_differences (isClosed_Icc.union isClosed_Ici)
    (k := 2) ?_, by norm_num [closedExample]⟩
  intro β _ hβ
  by_contra! h
  have hgt (i j : Fin 3) (hij : i < j) : 1 < β j - β i := by
    by_contra! hle
    exact h i j hij (Or.inl ⟨sub_nonneg.mpr (hβ hij.le), hle⟩)
  apply h 0 2 (by decide)
  apply Or.inr
  change 2 ≤ β 2 - β 0
  linarith [hgt 0 1 (by decide), hgt 1 2 (by decide)]

-- Removing the dense coset √2 + ℚ from the half-line shows where closedness enters.
private def holes : Set ℝ := {x | ∃ q : ℚ, x = Real.sqrt 2 + q}

private lemma add_not_mem_holes {x y : ℝ} (hx : x ∈ holes) (hy : y ∈ holes) :
    x + y ∉ holes := by
  rintro ⟨s, hs⟩
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨r, rfl⟩ := hy
  apply irrational_sqrt_two
  refine ⟨s - q - r, ?_⟩
  push_cast
  linarith

private lemma holes_near_zero (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ Ioo 0 ε, x ∈ holes := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show -Real.sqrt 2 < ε - Real.sqrt 2 by linarith)
  exact ⟨Real.sqrt 2 + q, ⟨by linarith, by linarith⟩, q, rfl⟩

example :
    (∀ β : Fin 3 → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ Ici 0 \ holes) ∧
    ¬ ∃ c > (0 : ℝ), Icc 0 c ⊆ Ici 0 \ holes := by
  constructor
  · intro β _ hβ
    by_contra! h
    have hmem (i j : Fin 3) (hij : i < j) : β j - β i ∈ holes := by
      by_contra hd
      exact h i j hij ⟨sub_nonneg.mpr (hβ hij.le), hd⟩
    have hsum := add_not_mem_holes (hmem 0 1 (by decide)) (hmem 1 2 (by decide))
    rw [show (β 1 - β 0) + (β 2 - β 1) = β 2 - β 0 by ring] at hsum
    exact hsum (hmem 0 2 (by decide))
  · rintro ⟨c, hc, hsub⟩
    obtain ⟨x, hx, hxS⟩ := holes_near_zero c hc
    exact (hsub ⟨hx.1.le, hx.2.le⟩).2 hxS

#print axioms ErdosSwarm.Erdos5.exists_avoiding_tuple_of_small_omissions
#print axioms ErdosSwarm.Erdos5.initial_interval_of_finite_differences
#print axioms ErdosSwarm.Erdos5.pintz_of_banks_freiberg_maynard
#print axioms ErdosSwarm.Erdos5.pintz_of_merikoski
