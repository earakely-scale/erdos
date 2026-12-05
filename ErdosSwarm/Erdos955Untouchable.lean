import ErdosSwarm.Erdos929
import ErdosSwarm.Erdos955AliquotResidues
import ErdosSwarm.Erdos955EvenAliquotMultiples

/-!
# Lower density of untouchable numbers

Among multiples of an even modulus `m`, represented values have an even preimage
or belong to the density-zero set of even values with an odd preimage. Subtracting
these contributions leaves lower density at least `1/m - 1/s(m)` for untouchable
multiples. At `m = 12` this gives the bound `1/48` of Banks and Luca,
*Nonaliquots and Robbins numbers* (2005), cited in the pinned Erdős #418 statement.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Topology

/-- Zero is the only multiple of `m` in `[0,m)`, so its multiples have density `1/m`. -/
theorem hasDensity_multiples {m : ℕ} (hm : 0 < m) :
    {y : ℕ | m ∣ y}.HasDensity (1 / (m : ℝ)) := by
  have hper : Function.Periodic (fun y : ℕ => m ∣ y) m :=
    fun _ => propext (Nat.dvd_add_left (dvd_refl m))
  have hfilter : (range m).filter (m ∣ ·) = {0} := by
    ext y
    simp only [mem_filter, mem_range, mem_singleton]
    exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1, fun h => h ▸ ⟨hm, dvd_zero _⟩⟩
  simpa only [Nat.count_eq_card_filter_range, hfilter, card_singleton, Nat.cast_one] using
    ErdosSwarm.Erdos929.hasDensity_of_periodic hm hper

/-- The untouchable numbers are the complement of the range of the aliquot sum. -/
theorem setOf_isUntouchable_eq_compl_range_s :
    {y : ℕ | y.IsUntouchable} = (Set.range s)ᶜ :=
  Set.ext fun _ => Nat.isUntouchable_iff_sigma

/-- For every even abundant modulus, the untouchable multiples have lower
density at least the difference of the reciprocals of `m` and `s m`. -/
theorem sub_le_lowerDensity_untouchable_multiples {m : ℕ} (hm : 0 < m) (he : Even m)
    (hab : m < s m) :
    1 / (m : ℝ) - 1 / (s m : ℝ) ≤ {y : ℕ | m ∣ y ∧ y.IsUntouchable}.lowerDensity := by
  let M : Set ℕ := {y | m ∣ y}
  let U : Set ℕ := {y | m ∣ y ∧ y.IsUntouchable}
  let O : Set ℕ := {y | Even y ∧ ∃ n, Odd n ∧ s n = y}
  have hcover : M ⊆ (U ∪ evenAliquotMultiples m) ∪ O := by
    intro y hy
    by_cases h : y ∈ Set.range s
    · obtain ⟨n, rfl⟩ := h
      rcases Nat.even_or_odd n with hn | hn
      · exact Or.inl (Or.inr ⟨hy, n, hn, rfl⟩)
      · exact Or.inr ⟨even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hy), n, hn, rfl⟩
    · exact Or.inl (Or.inl ⟨hy, Nat.isUntouchable_iff_sigma.mpr h⟩)
  have hcount (X : ℕ) :
      M.partialDensity Set.univ X - O.partialDensity Set.univ X ≤
        U.partialDensity Set.univ X + (evenAliquotMultiples m).partialDensity Set.univ X :=
    (sub_le_iff_le_add.mpr (partialDensity_le_add_of_subset_union hcover X)).trans
      (partialDensity_le_add_of_subset_union Set.Subset.rfl X)
  have hMO : Tendsto (fun X => M.partialDensity Set.univ X - O.partialDensity Set.univ X)
      atTop (𝓝 (1 / (m : ℝ))) := by
    simpa using (hasDensity_multiples hm).sub hasDensity_zero_even_aliquot_of_odd
  have hR := upperDensity_evenAliquotMultiples_le hm (hm.trans hab)
  change _ ≤ U.lowerDensity
  apply (le_liminf_iff (isCoboundedUnder_ge_of_le atTop (U.partialDensity_le_one Set.univ))
    (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)).mpr
  intro b hb
  -- Choose an eventual upper bound for the even-input contribution that leaves room for `b`.
  obtain ⟨c, hsc, hcb⟩ := exists_between (show 1 / (s m : ℝ) < 1 / (m : ℝ) - b by linarith)
  filter_upwards [hMO.eventually_const_lt (show b + c < 1 / (m : ℝ) by linarith),
    eventually_lt_of_limsup_lt (hR.trans_lt hsc)
      (isBoundedUnder_of ⟨1, (evenAliquotMultiples m).partialDensity_le_one Set.univ⟩)]
    with X hMX hRX
  linarith only [hMX, hRX, hcount X]

/-- Banks and Luca's unconditional lower bound for the untouchable numbers. -/
theorem one_div_48_le_lowerDensity_untouchable :
    (1 / 48 : ℝ) ≤ {y : ℕ | y.IsUntouchable}.lowerDensity := by
  have h12 := sub_le_lowerDensity_untouchable_multiples (m := 12) (by decide) (by decide)
    (by rw [_root_.Erdos955.s_twelve]; decide)
  rw [_root_.Erdos955.s_twelve] at h12
  norm_num at h12
  exact h12.trans (lowerDensity_mono_nat fun _ hy => hy.2)

/-- The set witnessing the empty-preimage variant for #955 consists of all untouchables. -/
theorem preimage_untouchable_eq_empty : s ⁻¹' {y : ℕ | y.IsUntouchable} = ∅ := by
  rw [setOf_isUntouchable_eq_compl_range_s]
  simp

end ErdosSwarm.Erdos955
