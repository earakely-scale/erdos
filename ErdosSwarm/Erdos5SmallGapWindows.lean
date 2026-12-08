import ErdosSwarm.Erdos5SmallGapLowerDensity

/-!
# Small central prime gaps in fixed windows

Write `g n` for the gap between primes of indices `n` and `n+1`, divided by `log n`.
For each fixed radius `r`, a positive proportion of starts in every sufficiently long
prefix have a central gap at most `1 - η` and all `2r + 1` gaps at least `η`, for
some `η > 0`. The lower density of gaps in `(0, 1)` supplies the centers. The sieve
bound controls losses near zero at every offset and near one at the center.
-/

open Filter Finset
open _root_.Erdos5 (normalizedGap normalizedGap_nonneg)
open scoped Classical NNReal

namespace ErdosSwarm.Erdos5

private def badGap (η : ℝ) (n : ℕ) : Prop :=
  normalizedGap n ∈ Set.Ioo (-η) η ∨ normalizedGap n ∈ Set.Ioo (1 - η) 1

/-- The sieve estimate in terms of the number of indices strictly below the cutoff. -/
private theorem eventually_card_Ioo_le {K : ℝ≥0} (hK : SieveBound K) {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (((range N).filter fun n => normalizedGap n ∈ Set.Ioo a b).card : ℝ) ≤
      (K * (b - a) + ε) * N := by
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [hK a b hab ε hε] with N hN
  rw [empiricalGapLaw_real_eq_partialDensity N measurableSet_Ioo, partialDensity_univ_eq,
    div_le_iff₀ (by positivity)] at hN
  simpa only [Set.mem_ofPred_eq] using hN

/-- The two intervals around the boundaries can have arbitrarily small combined frequency. -/
private theorem exists_sparse_badGap {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ᶠ N : ℕ in atTop,
      (((range N).filter (badGap η)).card : ℝ) ≤ δ * N := by
  obtain ⟨K, hK⟩ := exists_sieveBound
  have hden : 0 < 8 * ((K : ℝ) + 1) := by positivity
  obtain ⟨η, hη, hη'⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hδ hden))
  obtain ⟨hhalf, hwidth⟩ := lt_min_iff.mp hη'
  have hwidth' := (lt_div_iff₀ hden).mp hwidth
  have hzero : K * (η - -η) + δ / 4 ≤ δ / 2 := by nlinarith
  have hone : K * (1 - (1 - η)) + δ / 4 ≤ δ / 2 := by nlinarith
  refine ⟨η, ⟨hη, hhalf⟩, ?_⟩
  filter_upwards [eventually_card_Ioo_le hK (a := -η) (b := η) (by linarith)
      (show 0 < δ / 4 by positivity),
    eventually_card_Ioo_le hK (a := 1 - η) (b := 1) (by linarith)
      (show 0 < δ / 4 by positivity)] with N h0 h1
  have hcard := card_union_le
    ((range N).filter fun n => normalizedGap n ∈ Set.Ioo (-η) η)
    ((range N).filter fun n => normalizedGap n ∈ Set.Ioo (1 - η) 1)
  rw [← filter_or] at hcard
  have hcard' : (((range N).filter (badGap η)).card : ℝ) ≤
      ((range N).filter fun n => normalizedGap n ∈ Set.Ioo (-η) η).card +
      ((range N).filter fun n => normalizedGap n ∈ Set.Ioo (1 - η) 1).card := by
    unfold badGap
    exact_mod_cast hcard
  linarith [mul_le_mul_of_nonneg_right hzero (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg (α := ℝ) N)]

/-- Counting `P (n + r)` instead of `P n` loses at most the first `r` indices. -/
private theorem card_le_add_shift (P : ℕ → Prop) [DecidablePred P] (N r : ℕ) :
    ((range N).filter P).card ≤ r + ((range N).filter fun n => P (n + r)).card := by
  have hsplit : ((range (r + N)).filter P).card =
      ((range r).filter P).card + ((range N).filter fun n => P (n + r)).card := by
    simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one, Nat.add_comm r] using
      sum_range_add (fun n => if P n then (1 : ℕ) else 0) r N
  calc
    _ ≤ ((range (r + N)).filter P).card :=
      card_le_card (filter_subset_filter _ (range_subset_range.mpr (by omega)))
    _ = _ := hsplit
    _ ≤ _ := Nat.add_le_add_right ((card_filter_le _ _).trans_eq (card_range r)) _

/-- Each bad gap in the extended prefix spoils at most `2r + 1` different starts. -/
private theorem card_small_le_windows_add_bad (N r : ℕ) {η : ℝ} (hη : 0 < η) :
    ((range N).filter fun n => normalizedGap n ∈ Set.Ioo 0 1).card ≤
      r + ((range N).filter fun n => normalizedGap (n + r) ≤ 1 - η ∧
        ∀ j ≤ 2 * r, η ≤ normalizedGap (n + j)).card +
      (2 * r + 1) * ((range (N + 2 * r)).filter (badGap η)).card := by
  let good := (range N).filter fun n => normalizedGap (n + r) ≤ 1 - η ∧
    ∀ j ≤ 2 * r, η ≤ normalizedGap (n + j)
  let bad (j : ℕ) := (range N).filter fun n => badGap η (n + j)
  let offsets := range (2 * r + 1)
  have hcover : ((range N).filter fun n => normalizedGap (n + r) ∈ Set.Ioo 0 1) ⊆
      good ∪ offsets.biUnion bad := by
    intro n hn
    obtain ⟨hn, hc⟩ := mem_filter.mp hn
    by_cases hbad : ∃ j ≤ 2 * r, badGap η (n + j)
    · obtain ⟨j, hj, hb⟩ := hbad
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨j, mem_range.mpr (by omega), mem_filter.mpr ⟨hn, hb⟩⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨hn, ?_, ?_⟩)
      · exact le_of_not_gt fun h => hbad ⟨r, by omega, Or.inr ⟨h, hc.2⟩⟩
      · intro j hj
        exact le_of_not_gt fun h => hbad ⟨j, hj, Or.inl
          ⟨(neg_lt_zero.mpr hη).trans_le (normalizedGap_nonneg _), h⟩⟩
  have hbadcard := card_biUnion_le_card_mul offsets bad
    ((range (N + 2 * r)).filter (badGap η)).card (by
      intro j hj
      have hj' : j < 2 * r + 1 := mem_range.mp hj
      apply card_le_card_of_injOn (· + j) _ (add_left_injective j).injOn
      intro n hn
      obtain ⟨hn, hb⟩ := mem_filter.mp hn
      have hn' := mem_range.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (show n + j < N + 2 * r by omega), hb⟩)
  change ((range N).filter fun n => normalizedGap n ∈ Set.Ioo 0 1).card ≤
    r + good.card + (2 * r + 1) * ((range (N + 2 * r)).filter (badGap η)).card
  have hoffsets : offsets.card = 2 * r + 1 := card_range _
  rw [hoffsets] at hbadcard
  calc
    _ ≤ r + ((range N).filter fun n => normalizedGap (n + r) ∈ Set.Ioo 0 1).card :=
      card_le_add_shift (fun n => normalizedGap n ∈ Set.Ioo 0 1) N r
    _ ≤ r + (good.card + (offsets.biUnion bad).card) :=
      Nat.add_le_add_left ((card_le_card hcover).trans (card_union_le _ _)) r
    _ ≤ r + good.card + (2 * r + 1) * ((range (N + 2 * r)).filter (badGap η)).card := by
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_left hbadcard _

/-- Every fixed window radius admits a positive proportion of starts with a central gap
at most `1 - η` and every gap in the window at least `η`, for some `0 < η < 1/2`. -/
theorem exists_pos_eventually_mul_le_card_smallGapWindow (r : ℕ) :
    ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      θ * N ≤ (((range N).filter fun n => normalizedGap (n + r) ≤ 1 - η ∧
        ∀ j ≤ 2 * r, η ≤ normalizedGap (n + j)).card : ℝ) := by
  obtain ⟨q, hq, hsmall⟩ := exists_pos_eventually_mul_lt_card_smallGap
  let L : ℕ := 2 * r + 1
  have hL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by dsimp [L]; omega)
  let δ := q / (8 * (L : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η, hη, hbad⟩ := exists_sparse_badGap hδ
  refine ⟨η, hη, q / 2, half_pos hq, ?_⟩
  filter_upwards [hsmall, (tendsto_add_atTop_nat (2 * r)).eventually hbad,
    eventually_ge_atTop (2 * r), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      ((r : ℝ) / (q / 4))] with N hN hB hNr hboundary
  have hr : (r : ℝ) ≤ q / 4 * N := by
    rw [div_le_iff₀ (by positivity), mul_comm] at hboundary
    exact hboundary
  have hcost : (L : ℝ) * ((range (N + 2 * r)).filter (badGap η)).card ≤ q / 4 * N := calc
    _ ≤ L * (δ * (N + 2 * r : ℕ)) := mul_le_mul_of_nonneg_left hB hL.le
    _ ≤ L * (δ * (2 * N : ℝ)) := by
      gcongr
      exact_mod_cast (show N + 2 * r ≤ 2 * N by omega)
    _ = _ := by dsimp [δ]; field_simp; ring
  have hc : (((range N).filter fun n => normalizedGap n ∈ Set.Ioo 0 1).card : ℝ) ≤
      r + (((range N).filter fun n => normalizedGap (n + r) ≤ 1 - η ∧
        ∀ j ≤ 2 * r, η ≤ normalizedGap (n + j)).card : ℕ) +
      (L : ℝ) * ((range (N + 2 * r)).filter (badGap η)).card := by
    exact_mod_cast card_small_le_windows_add_bad N r hη.1
  linarith

end ErdosSwarm.Erdos5
