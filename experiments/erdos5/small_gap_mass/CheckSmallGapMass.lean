import ErdosSwarm

/-! Checks for the measure and upper frequency of normalized prime gaps strictly between zero
and one, including the sieve constant three and the finite index count. -/

open ErdosSwarm.Erdos5 Filter MeasureTheory Set
open scoped Classical ENNReal NNReal

namespace CheckSmallGapMass

example {K : ℝ≥0} (hK : SieveBound K) :
    ENNReal.ofReal (1 / (2 * (K : ℝ) * (K + 1))) ≤
      volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 1) :=
  le_volume_limitPointSet_inter_Ioo_zero_one hK

example {K : ℝ≥0} (hK : SieveBound K) {θ : ℝ} (hθ : θ < 1 / (2 * ((K : ℝ) + 1))) :
    ∃ᶠ N : ℕ in atTop, θ < (empiricalGapLaw N : Measure ℝ).real (Ioo 0 1) :=
  frequently_lt_empiricalGapLaw_Ioo_zero_one hK hθ

example : 0 < volume ({x : ℝ | MapClusterPt x atTop _root_.Erdos5.normalizedGap} ∩ Ioo 0 1) :=
  volume_limitPointSet_inter_Ioo_zero_one_pos

example : ∃ θ > (0 : ℝ), ∃ᶠ N : ℕ in atTop,
    θ < (empiricalGapLaw N : Measure ℝ).real (Ioo 0 1) :=
  exists_pos_frequently_lt_empiricalGapLaw_Ioo_zero_one

-- The empirical law at N counts the indices strictly below the partial-density cutoff N + 1.
example : 0 < {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Ioo 0 1}.upperDensity := by
  let A := {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Ioo 0 1}
  obtain ⟨θ, hθ, hfreq⟩ := exists_pos_frequently_lt_empiricalGapLaw_Ioo_zero_one
  have hf : ∃ᶠ N : ℕ in atTop, θ ≤ A.partialDensity univ N := by
    apply (tendsto_add_atTop_nat 1).frequently
    exact hfreq.mono fun N h =>
      h.le.trans_eq (empiricalGapLaw_real_eq_partialDensity N measurableSet_Ioo)
  exact hθ.trans_le (le_limsup_of_frequently_le hf
    (isBoundedUnder_of ⟨1, A.partialDensity_le_one univ⟩))

example (hK : SieveBound 3) :
    ENNReal.ofReal (1 / 24 : ℝ) ≤ volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 1) := by
  convert le_volume_limitPointSet_inter_Ioo_zero_one hK using 1
  norm_num

-- At K = 3 the strict empirical bound holds beyond every cutoff, counting indices 0 through N.
example (hK : SieveBound 3) {θ : ℝ} (hθ : θ < 1 / 8) (B : ℕ) :
    ∃ N ≥ B, θ < (((Finset.range (N + 1)).filter fun n =>
      0 < _root_.Erdos5.normalizedGap n ∧ _root_.Erdos5.normalizedGap n < 1).card : ℝ) /
        (N + 1) := by
  have hθ' : θ < 1 / (2 * (((3 : ℝ≥0) : ℝ) + 1)) := by
    convert hθ using 1
    norm_num
  obtain ⟨N, hN, hm⟩ := frequently_atTop.mp (frequently_lt_empiricalGapLaw_Ioo_zero_one hK hθ') B
  rw [measureReal_def, empiricalGapLaw_apply N measurableSet_Ioo,
    ENNReal.toReal_ofReal (by positivity)] at hm
  exact ⟨N, hN, by simpa only [mem_Ioo] using hm⟩

#print axioms le_volume_limitPointSet_inter_Ioo_zero_one
#print axioms frequently_lt_empiricalGapLaw_Ioo_zero_one
#print axioms volume_limitPointSet_inter_Ioo_zero_one_pos
#print axioms exists_pos_frequently_lt_empiricalGapLaw_Ioo_zero_one

end CheckSmallGapMass
