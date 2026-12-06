import ErdosSwarm.Erdos955OrbitVisits

/-!
# Aliquot visits on invariant sets with injective aliquot sum

On a set where the aliquot sum is injective, distinct inputs with output at
most `Y` use distinct points of the target through `Y`. The upper output tail
then gives a preimage bound uniform in both the domain and the target. Forward
invariance lets us apply the same bound at each step of a finite orbit.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical

/-- Count the restricted preimage below `X` by the target through `Y` and the
positive inputs through `X` with output strictly greater than `Y`. -/
theorem card_aliquot_preimage_le_of_injOn {P : Set ℕ} (hinj : Set.InjOn s P)
    (A : Set ℕ) (X Y : ℕ) :
    ((range X).filter (· ∈ P ∩ s ⁻¹' A)).card ≤
      ((range (Y + 1)).filter (· ∈ A)).card + ((Ioc 0 X).filter fun n => Y < s n).card := by
  let B := (range (Y + 1)).filter (· ∈ A)
  let low := (range X).filter fun n => n ∈ P ∧ s n ∈ B
  let high := (Ioc 0 X).filter fun n => Y < s n
  have hlow : low.card ≤ B.card :=
    card_le_card_of_injOn s (fun _ hn => (mem_filter.mp hn).2.2)
      (hinj.mono fun _ hn => (mem_filter.mp hn).2.1)
  have hcover : (range X).filter (· ∈ P ∩ s ⁻¹' A) ⊆ low ∪ high := by
    intro n hn
    obtain ⟨hnX, hnP, hnA⟩ := mem_filter.mp hn
    rcases le_or_gt (s n) Y with hs | hs
    · exact mem_union_left _ (mem_filter.mpr ⟨hnX, hnP, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hs), hnA⟩⟩)
    · have hnpos : 0 < n := by
        apply Nat.pos_of_ne_zero
        rintro rfl
        simp [show s 0 = 0 by decide] at hs
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnpos, (mem_range.mp hnX).le⟩, hs⟩)
  exact ((card_le_card hcover).trans (card_union_le ..)).trans (Nat.add_le_add_right hlow _)

/-- One upper-density threshold bounds aliquot preimages simultaneously on
every domain on which the aliquot sum is injective. -/
theorem exists_upperDensity_aliquot_preimage_lt_of_injOn {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ P : Set ℕ, Set.InjOn s P → ∀ A : Set ℕ, A.upperDensity < δ →
      (P ∩ s ⁻¹' A).upperDensity < ε := by
  have hquarter : 0 < ε / 4 := by positivity
  obtain ⟨D, hD, htail⟩ := exists_multiplier_card_aliquot_outside_le hquarter
  refine ⟨ε / 4 / (D + 1 : ℝ), div_pos hquarter (by positivity), fun P hinj A hA => ?_⟩
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply limsup_le_of_le (u := (P ∩ s ⁻¹' A).partialDensity Set.univ)
    (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
  filter_upwards [eventually_card_below_linear_le_of_upperDensity_lt hD hquarter hA, htail,
    eventually_gt_atTop (0 : ℕ)] with X hsize htailX hX
  have hlarge : ((Ioc 0 X).filter fun n => D * X < s n).card ≤
      ((Ioc 0 X).filter fun n => D * s n ≤ X ∨ D * X < s n).card :=
    card_le_card (monotone_filter_right _ fun _ _ hn => Or.inr hn)
  rw [partialDensity_eq_filter, div_le_iff₀ (Nat.cast_pos.mpr hX : (0 : ℝ) < X)]
  calc
    _ ≤ (((range (D * X + 1)).filter (· ∈ A)).card : ℝ) +
        ((Ioc 0 X).filter fun n => D * X < s n).card := by
      exact_mod_cast card_aliquot_preimage_le_of_injOn hinj A X (D * X)
    _ ≤ ε / 4 * X + ε / 4 * X := add_le_add hsize ((Nat.cast_le.mpr hlarge).trans htailX)
    _ = ε / 2 * X := by ring

/-- For a fixed horizon, one threshold works for every invariant injective
domain and every target. Densities are taken among all natural numbers. -/
theorem exists_upperDensity_aliquot_orbit_visits_lt_of_injOn (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ P : Set ℕ, Set.MapsTo s P P → Set.InjOn s P →
      ∀ A : Set ℕ, A.upperDensity < δ →
        {n : ℕ | n ∈ P ∧ ∃ j ≤ k, s^[j] n ∈ A}.upperDensity < ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨ε, hε, fun P _ _ A hA => ?_⟩
    have hle : (P ∩ A).upperDensity ≤ A.upperDensity :=
      limsup_le_limsup (.of_forall (partialDensity_mono_nat Set.inter_subset_right))
        (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
        (isBoundedUnder_of ⟨1, A.partialDensity_le_one Set.univ⟩)
    simpa using hle.trans_lt hA
  | succ k ih =>
    obtain ⟨η, hη, hpre⟩ := exists_upperDensity_aliquot_preimage_lt_of_injOn (half_pos hε)
    obtain ⟨δ, hδ, hvisits⟩ := ih hη
    refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, fun P hmap hinj A hA => ?_⟩
    let V := {n : ℕ | n ∈ P ∧ ∃ j ≤ k, s^[j] n ∈ A}
    have hV : V.upperDensity < η := hvisits P hmap hinj A (hA.trans_le (min_le_right ..))
    have hcover : {n : ℕ | n ∈ P ∧ ∃ j ≤ k + 1, s^[j] n ∈ A} ⊆ A ∪ (P ∩ s ⁻¹' V) := by
      rintro n ⟨hnP, j, hj, hn⟩
      cases j with
      | zero => exact Or.inl hn
      | succ j => exact Or.inr ⟨hnP, hmap hnP, j, Nat.le_of_succ_le_succ hj, hn⟩
    exact (upperDensity_le_add_of_subset_union hcover).trans_lt
      ((add_lt_add (hA.trans_le (min_le_left ..)) (hpre P hinj V hV)).trans_eq (add_halves ε))

end ErdosSwarm.Erdos955
