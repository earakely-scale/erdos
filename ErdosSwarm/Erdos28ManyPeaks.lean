import ErdosSwarm.Erdos28LocalizedPeaks

/-!
# Many large representation counts at cutoffs of small first moment

Write `r(s)` for the ordered representation count of `s` and `M(X)` for its
sum over `s < X`. When `A + A` is cofinite and `M(X) ≤ 2X + K√X`, the
localized peak estimate gives a large count in an interval of target values.
Applying the estimate on disjoint intervals gives any fixed number of peaks.
Their common threshold depends only on `K` and their number.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise Topology

local notation "M(" A "," X ")" => (∑ s ∈ range X, sumRep A s : ℕ)

private theorem exists_peaks_below {K : ℝ} (hK : 0 ≤ K) (k : ℕ) {b : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop, (M(A,X) : ℝ) ≤ 2 * X + K * Real.sqrt X →
        ∃ S : Finset ℕ, S.card = k ∧ ∀ s ∈ S,
          (s : ℝ) < b * X ∧ c * Real.sqrt X < (sumRep A s : ℝ) := by
  induction k generalizing b with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ => .of_forall fun _ _ => ⟨∅, by simp⟩⟩
  | succ k ih =>
    -- A peak in (aX, bX) leaves the interval below aX for the preceding k peaks.
    let d := b / (6 * (K + Real.sqrt 2))
    have hden : 0 < K + Real.sqrt 2 := by positivity
    have hd : 0 < d := div_pos hb (by positivity)
    have hdb : 3 * d * (K + Real.sqrt 2) < b := by
      dsimp [d]
      field_simp
      linarith
    let a := min (b / 2) (d ^ 2 / 8)
    have ha : 0 < a := lt_min (by positivity) (by positivity)
    have hab : a ≤ b := (min_le_left ..).trans (half_le_self hb.le)
    have had : 4 * a < d ^ 2 := by
      linarith only [min_le_right (b / 2) (d ^ 2 / 8), sq_pos_of_pos hd]
    obtain ⟨c, hc, hprev⟩ := ih ha (hab.trans hb₁)
    refine ⟨min c d, lt_min hc hd, fun A hA => ?_⟩
    filter_upwards [hprev A hA,
      eventually_exists_large_sumRep_in_interval A hA hK ha.le hb hb₁ hd had hdb]
      with X hprevX hlocX hM
    obtain ⟨S, hcard, hS⟩ := hprevX hM
    obtain ⟨s, hsa, hsb, hs⟩ := hlocX hM
    have hsS : s ∉ S := fun h => (hS s h).1.not_gt hsa
    refine ⟨insert s S, by rw [card_insert_of_notMem hsS, hcard], ?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact ⟨hsb, (mul_le_mul_of_nonneg_right (min_le_right c d) (Real.sqrt_nonneg _)).trans_lt hs⟩
    · obtain ⟨hta, htc⟩ := hS t ht
      exact ⟨hta.trans_le (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg X)),
        (mul_le_mul_of_nonneg_right (min_le_left c d) (Real.sqrt_nonneg _)).trans_lt htc⟩

/-- At cutoffs with first moment at most `2X + K√X`, at least `k` targets have
more than `c√X` representations. The same `c > 0` works for every cofinite basis. -/
theorem exists_many_sumRep_peaks_of_first_moment_le {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ X : ℕ in atTop, (M(A,X) : ℝ) ≤ 2 * X + K * Real.sqrt X →
        k ≤ ((range X).filter (fun s => c * Real.sqrt X < (sumRep A s : ℝ))).card := by
  obtain ⟨c, hc, h⟩ := exists_peaks_below hK k zero_lt_one le_rfl
  refine ⟨c, hc, fun A hA => ?_⟩
  filter_upwards [h A hA] with X hX hM
  obtain ⟨S, hcard, hS⟩ := hX hM
  rw [← hcard]
  apply card_le_card
  intro s hs
  obtain ⟨hsX, hpeak⟩ := hS s hs
  rw [one_mul] at hsX
  exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hsX), hpeak⟩

/-- If a bounded number of erasures at each cutoff leaves maximum representation
count `o(√X)`, the signed first-moment excess divided by `√X` tends to infinity. -/
theorem tendsto_first_moment_excess_of_trimmed_peaks (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (E : ℕ → Finset ℕ) {k : ℕ} (hsize : ∀ᶠ X : ℕ in atTop, (E X).card ≤ k)
    (hmax : Tendsto (fun X : ℕ => (((range X \ E X).sup (sumRep A) : ℕ) : ℝ) / Real.sqrt X)
      atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((M(A,X) : ℝ) - 2 * X) / Real.sqrt X)
      atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  let K := max B 0
  have hK : 0 ≤ K := le_max_right ..
  obtain ⟨c, hc, hpeaks⟩ := exists_many_sumRep_peaks_of_first_moment_le hK (k + 1)
  filter_upwards [hpeaks A hA, hmax.eventually_lt_const hc, hsize, eventually_gt_atTop 0]
    with X hpeaksX hsmall hsizeX hX
  have hroot : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hX)
  by_contra! hlow
  have hM : (M(A,X) : ℝ) ≤ 2 * X + K * Real.sqrt X := by
    have hBK := mul_le_mul_of_nonneg_right (le_max_left B 0) hroot.le
    linarith only [(div_lt_iff₀ hroot).mp hlow, hBK]
  obtain ⟨s, hs, hsE⟩ := exists_mem_notMem_of_card_lt_card (hsizeX.trans_lt (hpeaksX hM))
  obtain ⟨hsX, hrep⟩ := mem_filter.mp hs
  have hsurv : (sumRep A s : ℝ) ≤ ((range X \ E X).sup (sumRep A) : ℕ) :=
    Nat.cast_le.mpr (le_sup (mem_sdiff.mpr ⟨hsX, hsE⟩))
  exact (hrep.trans_le hsurv).not_gt ((div_lt_iff₀ hroot).mp hsmall)

/-- Pointwise `r(s) = o(√s)` gives the same divergence with no erased targets. -/
theorem tendsto_first_moment_excess_of_sumRep_div_sqrt (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    (hr : Tendsto (fun s : ℕ => (sumRep A s : ℝ) / Real.sqrt s) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((M(A,X) : ℝ) - 2 * X) / Real.sqrt X)
      atTop atTop := by
  apply tendsto_first_moment_excess_of_trimmed_peaks A hA (fun _ => ∅)
    (k := 0) (by simp)
  simp only [sdiff_empty]
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun X => hb.trans_le (by positivity), ?_⟩
  intro c hc
  -- Counts below N have a fixed maximum. Beyond N, use the pointwise hypothesis.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hr.eventually_lt_const hc).and (eventually_gt_atTop 0))
  have hroot : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinit := hroot.const_div_atTop (((range N).sup (sumRep A) : ℕ) : ℝ)
  filter_upwards [hinit.eventually_lt_const hc, eventually_gt_atTop 0] with X hsmall hX
  obtain ⟨s, hs, heq⟩ := exists_mem_eq_sup (range X) (nonempty_range_iff.mpr hX.ne') (sumRep A)
  rw [heq]
  by_cases hsN : s < N
  · have hle := le_sup (f := sumRep A) (mem_range.mpr hsN)
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Real.sqrt_nonneg _)).trans_lt hsmall
  · obtain ⟨hsc, hspos⟩ := hN s (Nat.le_of_not_gt hsN)
    have hsroot : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr hspos)
    apply (div_lt_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.mpr hX))).2
    apply ((div_lt_iff₀ hsroot).1 hsc).trans_le
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast (mem_range.mp hs).le)) hc.le

end ErdosSwarm.Erdos28
