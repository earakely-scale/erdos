import ErdosSwarm

/-! Root-import checks for an interval of fixed length in every long window (Erdős #5). -/

open ErdosSwarm.Erdos5

-- The general result, with the quantifier order of the task.
example {S : Set ℝ} {k : ℕ} (hS : IsClosed S)
    (h : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ S) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
      T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ S :=
  exists_uniform_interval_of_finite_differences hS h

-- The two conditional specializations, with the FC hypotheses taken by `type_of%`.
example (h : type_of% @_root_.Erdos5.erdos_5.variants.merikoski) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
      T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ _root_.Erdos5.limitPointSet :=
  uniform_intervals_of_merikoski h

example (h : type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
      T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ _root_.Erdos5.limitPointSet :=
  uniform_intervals_of_banks_freiberg_maynard h

-- The same hypotheses written out as in FC 5.lean.
example (h : ∀ β : Fin 4 → ℝ, Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ _root_.Erdos5.limitPointSet) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
      T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ _root_.Erdos5.limitPointSet :=
  uniform_intervals_of_merikoski h

example (h : ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ _root_.Erdos5.limitPointSet) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
      T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ _root_.Erdos5.limitPointSet :=
  uniform_intervals_of_banks_freiberg_maynard h

-- The left endpoint of each interval recovers the single-point bounded-gaps statement.
example (h : type_of% @_root_.Erdos5.erdos_5.variants.merikoski) :
    type_of% @_root_.Erdos5.erdos_5.variants.merikoski_bounded_gaps := by
  obtain ⟨δ, hδ, C, hC, hint⟩ := uniform_intervals_of_merikoski h
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨y, hTy, hyC, hsub⟩ := hint T hT
  exact ⟨y, hsub ⟨le_rfl, by linarith⟩, hTy, by linarith⟩

example (h : type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) :
    type_of% @_root_.Erdos5.erdos_5.variants.merikoski_bounded_gaps := by
  obtain ⟨δ, hδ, C, hC, hint⟩ := uniform_intervals_of_banks_freiberg_maynard h
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨y, hTy, hyC, hsub⟩ := hint T hT
  exact ⟨y, hsub ⟨le_rfl, by linarith⟩, hTy, by linarith⟩

-- A closed set with a genuine gap: `[0, 1] ∪ [2, ∞)`, which misses `(1, 2)`.

private def gapSet : Set ℝ := Set.Icc 0 1 ∪ Set.Ici 2

private lemma isClosed_gapSet : IsClosed gapSet := isClosed_Icc.union isClosed_Ici

-- Either a consecutive difference is at most one, or the outer difference is at least two.
private lemma three_differences (β : Fin 3 → ℝ) (hβ : Monotone β) :
    ∃ i j, i < j ∧ β j - β i ∈ gapSet := by
  by_contra! h
  have hgt (i j : Fin 3) (hij : i < j) : 1 < β j - β i := by
    by_contra! hle
    exact h i j hij (Or.inl ⟨sub_nonneg.mpr (hβ hij.le), hle⟩)
  apply h 0 2 (by decide)
  apply Or.inr
  change 2 ≤ β 2 - β 0
  linarith [hgt 0 1 (by decide), hgt 1 2 (by decide)]

example : ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∃ y : ℝ,
    T ≤ y ∧ y + δ ≤ T + C ∧ Set.Icc y (y + δ) ⊆ gapSet :=
  exists_uniform_interval_of_finite_differences (k := 2) isClosed_gapSet
    (fun β _ hβ => three_differences β hβ)

-- The gap is genuine, and the two points `0, 3/2` avoid every difference in the set.
example : (3 / 2 : ℝ) ∉ gapSet := by norm_num [gapSet]

example (i j : Fin 2) (hij : i < j) :
    ((3 / 2 : ℝ) * j.val - (3 / 2 : ℝ) * i.val) ∉ gapSet := by
  fin_cases i <;> fin_cases j <;> norm_num [gapSet] at *

-- So the window must have positive length: `[T, T + δ] ⊆ gapSet` fails at `T = 1`.
example (δ : ℝ) (hδ : 0 < δ) : ¬ Set.Icc 1 (1 + δ) ⊆ gapSet := by
  intro hsub
  have hm : 1 + min δ (1 / 2) ∈ gapSet :=
    hsub ⟨by linarith [lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2)],
      by linarith [min_le_left δ (1 / 2)]⟩
  rcases hm with ⟨-, h1⟩ | h2
  · linarith [lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2)]
  · linarith [show (2 : ℝ) ≤ 1 + min δ (1 / 2) from h2, min_le_right δ (1 / 2)]

#print axioms ErdosSwarm.Erdos5.exists_thick_cover_of_finite_differences
#print axioms ErdosSwarm.Erdos5.exists_uniform_interval_of_finite_differences
#print axioms ErdosSwarm.Erdos5.uniform_intervals_of_merikoski
#print axioms ErdosSwarm.Erdos5.uniform_intervals_of_banks_freiberg_maynard
