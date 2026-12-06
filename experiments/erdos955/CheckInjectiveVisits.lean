import ErdosSwarm

/-! Root-import checks for finite aliquot visits on invariant injective domains. -/

namespace CheckInjectiveVisits

open Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

private def visits (P A : Set ℕ) (k : ℕ) : Set ℕ :=
  {n | n ∈ P ∧ ∃ j ≤ k, s^[j] n ∈ A}

example (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ P : Set ℕ, Set.MapsTo s P P → Set.InjOn s P →
      ∀ A : Set ℕ, A.upperDensity < δ → (visits P A k).upperDensity < ε :=
  exists_upperDensity_aliquot_orbit_visits_lt_of_injOn k hε

example (A : Set ℕ) (k : ℕ) : visits ∅ A k = ∅ := by
  ext n
  simp [visits]

example (P A : Set ℕ) : visits P A 0 = P ∩ A := by
  ext n
  simp [visits]

private def pair : Set ℕ := {220, 284}

private theorem s220 : s 220 = 284 := by decide +kernel
private theorem s284 : s 284 = 220 := by decide +kernel

private theorem mapsTo_pair : Set.MapsTo s pair pair := by
  intro n hn
  rcases (show n = 220 ∨ n = 284 from hn) with rfl | rfl <;> simp [pair, s220, s284]

private theorem injOn_pair : Set.InjOn s pair := by
  apply Set.injOn_pair.mpr
  norm_num [s220, s284]

-- The same threshold works on both domains, for every target.
example (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ A : Set ℕ, A.upperDensity < δ →
      (visits ∅ A k).upperDensity < ε ∧ (visits pair A k).upperDensity < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_upperDensity_aliquot_orbit_visits_lt_of_injOn k hε
  exact ⟨δ, hδ, fun A hA =>
    ⟨h ∅ (Set.mapsTo_empty ..) (Set.injOn_empty s) A hA, h pair mapsTo_pair injOn_pair A hA⟩⟩

-- At horizon one, 220 reaches the target for the first time at the final step.
example : 220 ∉ visits pair {284} 0 ∧ 220 ∈ visits pair {284} 1 := by
  refine ⟨?_, ⟨by simp [pair], 1, le_rfl, s220⟩⟩
  norm_num [visits]

-- At X = 284 and D = 1 this visit has output exactly D * X.
open scoped Classical in
example : 220 ∈ (range 284).filter (fun n => n ∈ pair ∧ s n = 284) ∧
    s 220 ∈ (range (1 * 284 + 1)).filter (· = 284) ∧
    s 220 ∉ range (1 * 284) ∧ 220 ∉ (Ioc 0 284).filter (fun n => 1 * 284 < s n) := by
  norm_num [mem_filter, mem_range, mem_Ioc, pair, s220]

-- Input zero is counted on the low-output side even at output cutoff zero.
example : (range 1).filter (fun n => n = 0 ∧ s n = 0) = {0} ∧
    (range (0 + 1)).filter (· = 0) = {0} ∧ (Ioc 0 1).filter (fun n => 0 < s n) = ∅ := by
  decide +kernel

#print axioms card_aliquot_preimage_le_of_injOn
#print axioms exists_upperDensity_aliquot_preimage_lt_of_injOn
#print axioms exists_upperDensity_aliquot_orbit_visits_lt_of_injOn

end CheckInjectiveVisits
