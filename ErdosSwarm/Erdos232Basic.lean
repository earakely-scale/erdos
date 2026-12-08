import ErdosSwarm.Erdos232Third

/-!
# Elementary density bounds for Erdős problem 232

Ball densities are bounded by one for every radius. Monotonicity of volume
then passes to the limsup defining upper density. The empty set attains
upper density zero among the sets defining `m₁`.
-/

open Filter MeasureTheory

namespace ErdosSwarm.Erdos232

local notation "P" => EuclideanSpace ℝ (Fin 2)

theorem ballDensity_le_one (A : Set P) (R : ℝ) : Erdos232.ballDensity A R ≤ 1 := by
  refine div_le_one_of_le₀ ?_ ENNReal.toReal_nonneg
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)

theorem upperDensity_nonneg (A : Set P) : 0 ≤ Erdos232.upperDensity A :=
  le_limsup_of_frequently_le (Eventually.of_forall (ballDensity_nonneg A)).frequently
    (isBoundedUnder_of ⟨1, ballDensity_le_one A⟩)

theorem upperDensity_mono {A B : Set P} (h : A ⊆ B) :
    Erdos232.upperDensity A ≤ Erdos232.upperDensity B := by
  refine limsup_le_limsup (.of_forall fun R => ?_)
    (isCoboundedUnder_le_of_le atTop (ballDensity_nonneg A))
    (isBoundedUnder_of ⟨1, ballDensity_le_one B⟩)
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  exact measureReal_mono (Set.inter_subset_inter_left _ h)
    (measure_inter_ne_top_of_right_ne_top measure_ball_lt_top.ne)

theorem upperDensity_empty : Erdos232.upperDensity ∅ = 0 := by
  have h (R : ℝ) : Erdos232.ballDensity ∅ R = 0 := by simp [Erdos232.ballDensity]
  rw [Erdos232.upperDensity, funext h, limsup_const]

theorem zero_le_m₁ : 0 ≤ Erdos232.m₁ := by
  refine le_csSup ⟨1 / 3, ?_⟩
    ⟨∅, nullMeasurableSet_empty, fun _ hx => hx.elim, upperDensity_empty⟩
  rintro d ⟨A, hA, hfree, rfl⟩
  exact upperDensity_le_third hA hfree

end ErdosSwarm.Erdos232
