import ErdosSwarm.Erdos955AliquotResidues
import ErdosSwarm.Erdos955FiniteTargets

/-!
# Upper density of visits along a finite aliquot orbit

The Erdős–Granville–Pomerance–Spiro conjecture is equivalent to uniform control
of the upper density of an aliquot preimage in terms of the upper density of
its target. Under the conjecture one threshold controls all visits through a
fixed time, including the initial input and the final iterate.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical

/-- A two-set cover bounds the upper natural density by the sum of the two upper densities. -/
theorem upperDensity_le_add_of_subset_union {A B E : Set ℕ} (h : A ⊆ B ∪ E) :
    A.upperDensity ≤ B.upperDensity + E.upperDensity := by
  apply le_add_of_forall_lt
  intro b hb e he
  apply limsup_le_of_le (u := A.partialDensity Set.univ)
    (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
  filter_upwards [eventually_lt_of_limsup_lt hb
    (isBoundedUnder_of ⟨1, B.partialDensity_le_one Set.univ⟩),
    eventually_lt_of_limsup_lt he
    (isBoundedUnder_of ⟨1, E.partialDensity_le_one Set.univ⟩)] with X hB hE
  exact (partialDensity_le_add_of_subset_union h X).trans (add_le_add hB.le hE.le)

private theorem exists_upperDensity_preimage_lt_of_finiteTargetBound (h : FiniteTargetBound)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ A : Set ℕ,
      A.upperDensity < δ → (s ⁻¹' A).upperDensity < ε := by
  have hquarter : 0 < ε / 4 := by positivity
  obtain ⟨κ, hκ, hfinite⟩ := h (ε / 4) hquarter
  obtain ⟨D, hD, htail⟩ := exists_multiplier_card_aliquot_outside_le hquarter
  refine ⟨κ / (D + 1 : ℝ), div_pos hκ (by positivity), fun A hA => ?_⟩
  let P := {n : ℕ | 0 < n ∧ s n ∈ A}
  have hP : P.upperDensity ≤ ε / 2 := by
    apply limsup_le_of_le (u := P.partialDensity Set.univ)
      (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
    filter_upwards [hfinite, htail, eventually_card_below_linear_le_of_upperDensity_lt hD hκ hA,
      eventually_gt_atTop (0 : ℕ)] with X hfiniteX htailX hsize hX
    let B := (range (D * X + 1)).filter (· ∈ A)
    let hits := (Ioc 0 X).filter fun n => s n ∈ B
    let outside := (Ioc 0 X).filter fun n => D * s n ≤ X ∨ D * X < s n
    have hsub : (range X).filter (· ∈ P) ⊆ hits ∪ outside := by
      intro n hn
      obtain ⟨hnX, hnP⟩ := mem_filter.mp hn
      have hnI := mem_Ioc.mpr ⟨hnP.1, (mem_range.mp hnX).le⟩
      by_cases hlarge : D * X < s n
      · exact mem_union_right _ (mem_filter.mpr ⟨hnI, Or.inr hlarge⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hnI, mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hlarge)), hnP.2⟩⟩)
    rw [partialDensity_eq_filter]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hX : (0 : ℝ) < X)).mpr
    calc
      _ ≤ (hits.card : ℝ) + outside.card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
      _ ≤ ε / 4 * X + ε / 4 * X := add_le_add (hfiniteX B hsize) htailX
      _ = ε / 2 * X := by ring
  -- The finite-target estimate counts positive inputs. The singleton supplies input zero.
  have hzero : ({0} : Set ℕ).upperDensity = 0 :=
    (Nat.hasDensity_zero_of_finite (Set.finite_singleton 0)).limsup_eq
  calc
    (s ⁻¹' A).upperDensity ≤ P.upperDensity + ({0} : Set ℕ).upperDensity :=
      upperDensity_le_add_of_subset_union (by
        intro n hn
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · exact Or.inr rfl
        · exact Or.inl ⟨hnpos, hn⟩)
    _ < ε := by rw [hzero, add_zero]; exact hP.trans_lt (half_lt_self hε)

/-- The pinned Erdős #955 statement is equivalent to a single positive
upper-density threshold working for every target at each tolerance. -/
theorem erdos_955_iff_uniform_upperDensity_preimage :
    (type_of% @_root_.Erdos955.erdos_955) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ A : Set ℕ,
        A.upperDensity < δ → (s ⁻¹' A).upperDensity < ε := by
  constructor
  · intro h ε hε
    exact exists_upperDensity_preimage_lt_of_finiteTargetBound
      (erdos_955_iff_finiteTargetBound.mp h) hε
  · intro h A hA
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hpre⟩ := h ε hε
    exact eventually_lt_of_limsup_lt (hpre A (hA.limsup_eq.trans_lt hδ))
      (isBoundedUnder_of ⟨1, (s ⁻¹' A).partialDensity_le_one Set.univ⟩)

/-- Assuming Erdős #955, the set of inputs visiting a target at least once
through time `k` has small upper density uniformly over all sufficiently small targets. -/
theorem exists_upperDensity_aliquot_orbit_visits_lt (h : type_of% @_root_.Erdos955.erdos_955)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ A : Set ℕ, A.upperDensity < δ →
      {n : ℕ | ∃ j ≤ k, s^[j] n ∈ A}.upperDensity < ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨ε, hε, fun A hA => ?_⟩
    simpa using hA
  | succ k ih =>
    obtain ⟨η, hη, hpre⟩ := erdos_955_iff_uniform_upperDensity_preimage.mp h (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hvisits⟩ := ih hη
    refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, fun A hA => ?_⟩
    let V := {n : ℕ | ∃ j ≤ k, s^[j] n ∈ A}
    have hV : V.upperDensity < η := hvisits A (hA.trans_le (min_le_right ..))
    have hcover : {n : ℕ | ∃ j ≤ k + 1, s^[j] n ∈ A} ⊆ A ∪ s ⁻¹' V := by
      rintro n ⟨j, hj, hn⟩
      cases j with
      | zero => exact Or.inl hn
      | succ j => exact Or.inr ⟨j, Nat.le_of_succ_le_succ hj, hn⟩
    exact (upperDensity_le_add_of_subset_union hcover).trans_lt
      ((add_lt_add (hA.trans_le (min_le_left ..)) (hpre V hV)).trans_eq (add_halves ε))

end ErdosSwarm.Erdos955
