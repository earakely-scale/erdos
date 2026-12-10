import ErdosSwarm

/-!
Fixture for Erdős #120, `variants.finite_set` (Steinhaus): for finite `A`, `¬ Erdos120For A`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Set MeasureTheory ErdosSwarm.Erdos120Finite

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos120.erdos_120.variants.finite_set :=
  @ErdosSwarm.Results.erdos_120_variants_finite_set

namespace Erdos120

-- the FC statement, token for token (FC 120.lean, inside `namespace Erdos120`, `open Set
-- MeasureTheory`)
example {A : Set ℝ} (h : A.Finite) : ¬ Erdos120For A :=
  ErdosSwarm.Results.erdos_120_variants_finite_set h

end Erdos120

-- the unpacked form: every measurable `E` of positive measure contains some `a • A + b`, `a ≠ 0`
example {A : Set ℝ} (h : A.Finite) (E : Set ℝ) (hE : MeasurableSet E) (hpos : 0 < volume E) :
    ∃ a b : ℝ, a ≠ 0 ∧ (fun x => a * x + b) '' A ⊆ E := by
  by_contra hno
  push Not at hno
  exact ErdosSwarm.Results.erdos_120_variants_finite_set h ⟨E, hE, hpos, hno⟩

-- instances: `{0, 1, 2, 3}` and `{0, 1, 3, 7}` (finite), the empty set, and a singleton
example : ¬ Erdos120.Erdos120For ({0, 1, 2, 3} : Set ℝ) :=
  ErdosSwarm.Results.erdos_120_variants_finite_set (by simp)
example : ¬ Erdos120.Erdos120For ({0, 1, 3, 7} : Set ℝ) :=
  ErdosSwarm.Results.erdos_120_variants_finite_set (by simp)
example : ¬ Erdos120.Erdos120For (∅ : Set ℝ) :=
  ErdosSwarm.Results.erdos_120_variants_finite_set finite_empty
example : ¬ Erdos120.Erdos120For ({Real.pi} : Set ℝ) :=
  ErdosSwarm.Results.erdos_120_variants_finite_set (finite_singleton _)

-- Steinhaus on a concrete set: `[0, 1] ∪ [5, 6]` contains a positive homothetic copy of
-- `{0, 1, 2, 3}`, with every point inside
example : ∃ t b : ℝ, 0 < t ∧ ∀ a ∈ ({0, 1, 2, 3} : Finset ℝ), t * a + b ∈ Icc 0 1 ∪ Icc 5 6 :=
  exists_homothetic_subset (measurableSet_Icc.union measurableSet_Icc)
    (by
      refine lt_of_lt_of_le ?_ (measure_mono subset_union_left)
      rw [Real.volume_Icc]; norm_num)
    {0, 1, 2, 3}

/-- info: 'ErdosSwarm.Results.erdos_120_variants_finite_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_120_variants_finite_set
