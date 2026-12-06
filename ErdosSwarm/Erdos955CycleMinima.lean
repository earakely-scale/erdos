import ErdosSwarm.Erdos955AliquotGrowthRuns
import ErdosSwarm.Erdos955OrbitStability

/-!
# Natural density of bounded-period aliquot cycles

Every member of a cycle of length at most `k` occurs among the first `k`
iterates of its least member. Thus the number of returning inputs below
`X` is at most `k` times the number of cycle minima below the same cutoff.
A nonconstant cycle starts above its minimum at the first step and reaches
the minimum again by time `k`. The finite growth theorem puts such minima
in a set of natural density zero. The fixed points have density zero by the
short-interval bound for the aliquot ratio.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical symmDiff Topology

/-- The least members of aliquot cycles with a positive return time at most `k`. -/
def aliquotCycleMinima (k : ℕ) : Set ℕ :=
  {m | m ∈ aliquotReturnSet k ∧ ∀ i : ℕ, m ≤ s^[i] m}

private theorem exists_least_on_cycle {f : ℕ → ℕ} {n j : ℕ} (hj : 0 < j)
    (h : Function.IsPeriodicPt f j n) :
    ∃ m ≤ n, Function.IsPeriodicPt f j m ∧ (∀ b : ℕ, m ≤ f^[b] m) ∧
      ∃ i < j, f^[i] m = n := by
  have horbit : ∃ m : ℕ, ∃ a : ℕ, f^[a] n = m := ⟨n, 0, rfl⟩
  let m := Nat.find horbit
  obtain ⟨a, ha⟩ : ∃ a : ℕ, f^[a] n = m := Nat.find_spec horbit
  have hmin (b : ℕ) : m ≤ f^[b] n := Nat.find_min' horbit ⟨b, rfl⟩
  have hmper : Function.IsPeriodicPt f j m := ha ▸ h.apply_iterate a
  refine ⟨m, hmin 0, hmper, fun b => ?_, ?_⟩
  · calc
      m ≤ f^[b + a] n := hmin (b + a)
      _ = f^[b] m := by rw [Function.iterate_add_apply, ha]
  · have hrep : f^[a % j] n = m := (h.iterate_mod_apply a).trans ha
    have hback : f^[j - a % j] m = n := by
      rw [← hrep, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt a hj).le]
      exact h
    exact ⟨(j - a % j) % j, Nat.mod_lt _ hj, (hmper.iterate_mod_apply _).trans hback⟩

/-- Each cycle of length at most `k` meeting `[0, X)` contributes its least
member to that interval and at most `k` returning inputs there. -/
theorem card_aliquotReturnSet_le_mul_cycleMinima (k X : ℕ) :
    ((range X).filter (· ∈ aliquotReturnSet k)).card ≤
      k * ((range X).filter (· ∈ aliquotCycleMinima k)).card := by
  let minima := (range X).filter (· ∈ aliquotCycleMinima k)
  let points := ((range k) ×ˢ minima).image fun p => s^[p.1] p.2
  have hsub : (range X).filter (· ∈ aliquotReturnSet k) ⊆ points := by
    intro n hn
    obtain ⟨hnX, j, hj, hjk, hret⟩ := mem_filter.mp hn
    obtain ⟨m, hmn, hmret, hmin, i, hij, hi⟩ := exists_least_on_cycle (f := s) hj hret
    have hm : m ∈ minima := mem_filter.mpr
      ⟨mem_range.mpr (hmn.trans_lt (mem_range.mp hnX)), ⟨j, hj, hjk, hmret⟩, hmin⟩
    exact mem_image.mpr ⟨(i, m), mem_product.mpr ⟨mem_range.mpr (hij.trans_le hjk), hm⟩, hi⟩
  calc
    _ ≤ points.card := card_le_card hsub
    _ ≤ ((range k) ×ˢ minima).card := card_image_le
    _ = _ := by rw [card_product, card_range]

private theorem hasDensity_zero_aliquot_fixed : {n : ℕ | s n = n}.HasDensity 0 := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro δ hδ
  obtain ⟨η, hη, hwindow⟩ := exists_radius_upperDensity_aliquotRatio_lt (half_pos hδ)
  let W := {n : ℕ | |aliquotRatio n - 1| ≤ η}
  have hcover : {n : ℕ | s n = n} ⊆ {0} ∪ W := by
    intro n hn
    rcases n.eq_zero_or_pos with rfl | hnpos
    · exact Or.inl rfl
    · right
      change |(s n : ℝ) / (n : ℝ) - 1| ≤ η
      rw [show s n = n from hn, div_self (Nat.cast_ne_zero.mpr hnpos.ne'), sub_self, abs_zero]
      exact hη.le
  have hzero := Nat.hasDensity_zero_of_finite (Set.finite_singleton (0 : ℕ))
  have hW : ∀ᶠ X : ℕ in atTop, W.partialDensity Set.univ X < δ / 2 :=
    eventually_lt_of_limsup_lt (hwindow 1)
      (isBoundedUnder_of ⟨1, W.partialDensity_le_one Set.univ⟩)
  filter_upwards [hzero.eventually_lt_const (half_pos hδ), hW] with X h0 hw
  exact (partialDensity_le_add_of_subset_union hcover X).trans_lt
    ((add_lt_add h0 hw).trans_eq (add_halves δ))

private theorem hasDensity_zero_aliquotCycleMinima (k : ℕ) :
    (aliquotCycleMinima k).HasDensity 0 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [aliquotCycleMinima, aliquotReturnSet]
  let E := {n : ℕ | (1 : ℝ) * n < s n} ∆ aliquotPowerGrowthSet k 1
  have hE : E.HasDensity 0 := (hasDensity_zero_aliquotGrowth_symmDiff hk zero_le_one).2
  have hcover : aliquotCycleMinima k ⊆ {n : ℕ | s n = n} ∪ E := by
    rintro m ⟨⟨j, hj, hjk, hret⟩, hmin⟩
    have hfirst : m ≤ s m := by simpa using hmin 1
    rcases hfirst.eq_or_lt with hfix | habundant
    · exact Or.inl hfix.symm
    · refine Or.inr (Or.inl ⟨by simpa using habundant, fun hg => ?_⟩)
      have hjgrow := hg j hj hjk
      simp [hret] at hjgrow
  have hsum : Tendsto (fun X => {n : ℕ | s n = n}.partialDensity Set.univ X +
      E.partialDensity Set.univ X) atTop (𝓝 0) := by
    simpa using hasDensity_zero_aliquot_fixed.add hE
  exact tendsto_const_nhds.squeeze hsum (fun _ => by positivity)
    (partialDensity_le_add_of_subset_union hcover)

/-- Inputs returning at any positive time through a fixed `k` have natural density zero. -/
theorem hasDensity_zero_bounded_aliquot_returns (k : ℕ) : (aliquotReturnSet k).HasDensity 0 := by
  have hbound : Tendsto (fun X => (k : ℝ) * (aliquotCycleMinima k).partialDensity Set.univ X)
      atTop (𝓝 0) := by simpa using (hasDensity_zero_aliquotCycleMinima k).const_mul (k : ℝ)
  refine tendsto_const_nhds.squeeze hbound (fun _ => by positivity) fun X => ?_
  simp only [partialDensity_eq_filter, ← mul_div_assoc, ← Nat.cast_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_aliquotReturnSet_le_mul_cycleMinima k X))
    (Nat.cast_nonneg X)

end ErdosSwarm.Erdos955
