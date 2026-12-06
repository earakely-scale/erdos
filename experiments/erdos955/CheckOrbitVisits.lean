import ErdosSwarm

/-! Root-import checks for uniform upper density and finite visits in Erdős #955. -/

namespace CheckOrbitVisits

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

private abbrev UniformPreimage : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ A : Set ℕ,
    A.upperDensity < δ → (s ⁻¹' A).upperDensity < ε

private def visits (k : ℕ) (A : Set ℕ) : Set ℕ :=
  {n | ∃ j ≤ k, s^[j] n ∈ A}

example (h : type_of% @_root_.Erdos955.erdos_955) : UniformPreimage :=
  erdos_955_iff_uniform_upperDensity_preimage.mp h

example (h : UniformPreimage) : type_of% @_root_.Erdos955.erdos_955 :=
  erdos_955_iff_uniform_upperDensity_preimage.mpr h

example (h : type_of% @_root_.Erdos955.erdos_955) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ A : Set ℕ, A.upperDensity < δ → (visits k A).upperDensity < ε :=
  exists_upperDensity_aliquot_orbit_visits_lt h k hε

example (A : Set ℕ) : visits 0 A = A := by
  ext n
  simp [visits]

example (h : type_of% @_root_.Erdos955.erdos_955) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ A : Set ℕ, A.upperDensity < δ → A.upperDensity < ε := by
  simpa using exists_upperDensity_aliquot_orbit_visits_lt h 0 hε

example : 0 ∈ visits 0 {0} := ⟨0, le_rfl, rfl⟩

example (k : ℕ) : visits k ∅ = ∅ := by
  ext n
  simp [visits]

example (h : type_of% @_root_.Erdos955.erdos_955) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (visits k ∅).upperDensity < ε := by
  obtain ⟨δ, hδ, hbound⟩ := exists_upperDensity_aliquot_orbit_visits_lt h k hε
  have hempty : (∅ : Set ℕ).upperDensity = 0 := (Set.HasDensity.empty Set.univ).limsup_eq
  exact hbound ∅ (hempty.trans_lt hδ)

-- The orbit 4 → 3 → 1 reaches the singleton for the first time at the final step.
example : 4 ∉ visits 1 {1} ∧ 4 ∈ visits 2 {1} := by
  constructor
  · rintro ⟨j, hj, hjmem⟩
    interval_cases j <;> revert hjmem <;> decide +kernel
  · exact ⟨2, le_rfl, by decide +kernel⟩

#print axioms erdos_955_iff_uniform_upperDensity_preimage
#print axioms exists_upperDensity_aliquot_orbit_visits_lt

end CheckOrbitVisits
