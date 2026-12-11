import ErdosSwarm.Erdos530Gap93.InfiniteDeletion
import ErdosSwarm.Erdos530Gap93.ProgressionPrefixes

/-!
# Frequencies of finite words in the Erdős #530 deletion mask

Read the positive sites in disjoint blocks of length `m`, with `true` marking a deletion.
Each block has the product law on words. The strong law for the indicator of each word
gives its frequency, simultaneously for all lengths and words. When `0 < p < 1` the
frequencies are positive, so every positive-length word occurs at arbitrarily late starts.

`infiniteDeletionLaw` extends the independent deletion model of Phal and Gemini to a single
infinite mask. [Paper](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap93

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

/-- The word on the sites `j*m+1, …, (j+1)*m` of the deletion mask. -/
def deletionBlock (m : ℕ) (ω : ℕ → Bool) (j : ℕ) (i : Fin m) : Bool :=
  ω (j * m + i.val + 1)

private theorem blockIndex_injective (m : ℕ) :
    Function.Injective (fun z : ℕ × Fin m => z.1 * m + z.2.val) := by
  cases m with
  | zero =>
    intro z
    exact z.2.elim0
  | succ m => exact (Nat.divModEquiv (m + 1)).symm.injective

/-- Dropping site zero and grouping the remaining bits in aligned blocks gives the product
of the individual word laws. -/
theorem measurePreserving_deletionBlock (p : unitInterval) (m : ℕ) :
    MeasurePreserving (deletionBlock m) (infiniteDeletionLaw p)
      (Measure.infinitePi fun _ : ℕ =>
        Measure.infinitePi fun _ : Fin m => bernoulliMeasure true false p) := by
  let site (z : ℕ × Fin m) := z.1 * m + z.2.val
  have hs : MeasurePreserving (fun (ω : ℕ → Bool) z => ω (site z)) (infiniteDeletionLaw p)
      (Measure.infinitePi fun _ : ℕ × Fin m => bernoulliMeasure true false p) :=
    ⟨measurable_pi_iff.mpr fun z => measurable_pi_apply (site z),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => bernoulliMeasure true false p)
        (blockIndex_injective m)⟩
  have hcurry := MeasurePreserving.mk (MeasurableEquiv.curry ℕ (Fin m) Bool).measurable
    (Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin m) => bernoulliMeasure true false p))
  exact (hcurry.comp hs).comp (measurePreserving_infiniteDeletionLaw_comp p Nat.succ_injective)

private theorem ae_word_frequency {m : ℕ} (μ : Measure (Fin m → Bool)) [IsProbabilityMeasure μ]
    (w : Fin m → Bool) :
    ∀ᵐ v ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun n : ℕ => (((range n).filter fun j => v j = w).card : ℝ) / n)
        atTop (𝓝 (μ.real {w})) := by
  let hit : (Fin m → Bool) → ℝ := ({w} : Set (Fin m → Bool)).indicator 1
  have hhit : Measurable hit := measurable_const.indicator (measurableSet_singleton w)
  let X (j : ℕ) (v : ℕ → Fin m → Bool) := hit (v j)
  have hEval (j : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j
  have hIndep := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => hit) (fun _ => hhit)
  have hint : Integrable (X 0) (Measure.infinitePi fun _ : ℕ => μ) :=
    (hEval 0).integrable_comp_of_integrable
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton w))
  have hmean : ∫ v, X 0 v ∂Measure.infinitePi (fun _ : ℕ => μ) = μ.real {w} :=
    ((hEval 0).hasLaw.integral_comp hhit.aestronglyMeasurable).trans
      (integral_indicator_one (measurableSet_singleton w))
  have h := strong_law_ae X hint (fun _ _ hij => hIndep.indepFun hij)
    (fun j => ((hEval j).hasLaw.identDistrib (hEval 0).hasLaw).comp hhit)
  rw [hmean] at h
  filter_upwards [h] with v hv
  refine hv.congr fun n => ?_
  simp only [X, hit, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, sum_boole,
    smul_eq_mul, inv_mul_eq_div]

private theorem deletionWord_mass (p : unitInterval) {m : ℕ} (w : Fin m → Bool) :
    (Measure.infinitePi fun _ : Fin m => bernoulliMeasure true false p).real {w} =
      ∏ i, (if w i then (p : ℝ) else 1 - p) := by
  rw [measureReal_def, Measure.infinitePi_eq_pi, Measure.pi_singleton, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  change (bernoulliMeasure true false p).real {w i} = _
  cases w i <;> simp

/-- Almost every mask has the product-law frequency simultaneously for all lengths and words. -/
theorem ae_tendsto_deletionBlock_frequency (p : unitInterval) :
    ∀ᵐ ω ∂infiniteDeletionLaw p, ∀ (m : ℕ) (w : Fin m → Bool),
      Tendsto (fun n : ℕ => (((range n).filter fun j => deletionBlock m ω j = w).card : ℝ) / n)
        atTop (𝓝 (∏ i, if w i then (p : ℝ) else 1 - p)) := by
  refine ae_all_iff.2 fun m => ae_all_iff.2 fun w => ?_
  have h := (measurePreserving_deletionBlock p m).quasiMeasurePreserving.ae
    (ae_word_frequency (Measure.infinitePi fun _ : Fin m => bernoulliMeasure true false p) w)
  simpa only [deletionWord_mass] using h

/-- For a nondegenerate deletion law every positive-length word occurs after every given offset. -/
theorem ae_exists_deletionWord_after (p : unitInterval) (h₀ : 0 < (p : ℝ)) (h₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂infiniteDeletionLaw p, ∀ (m : ℕ), 0 < m → ∀ (w : Fin m → Bool) (B : ℕ),
      ∃ s ≥ B, ∀ i, ω (s + i.val + 1) = w i := by
  filter_upwards [ae_tendsto_deletionBlock_frequency p] with ω hfreq
  intro m hm w B
  have hpos : 0 < ∏ i, (if w i then (p : ℝ) else 1 - p) := by
    apply prod_pos
    intro i _
    split_ifs
    · exact h₀
    · exact sub_pos.mpr h₁
  by_contra hnone
  have hcard (n : ℕ) : ((range n).filter fun j => deletionBlock m ω j = w).card ≤ B := by
    rw [← card_range B]
    apply card_le_card
    intro j hj
    rw [mem_range]
    by_contra! hB
    exact hnone ⟨j * m, hB.trans (Nat.le_mul_of_pos_right _ hm), congrFun (mem_filter.mp hj).2⟩
  apply hpos.not_ge
  exact le_of_tendsto_of_tendsto' (hfreq m w) (tendsto_const_div_atTop_nhds_zero_nat (B : ℝ))
    fun n => div_le_div_of_nonneg_right (by exact_mod_cast hcard n) (Nat.cast_nonneg n)

end ErdosSwarm.Erdos530Gap93
