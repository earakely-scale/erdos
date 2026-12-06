import ErdosSwarm.Erdos955IteratedImages
import ErdosSwarm.Erdos955UntouchableGcdSum

/-!
# Missing values of the iterated aliquot sum

In the gcd class of an even abundant divisor `d ∣ M`, the upper density of the
`k`th range is at most `φ(M/d)/M * (d/s(d))^k`. Subtracting from the class
density and summing over disjoint classes bounds the lower density of values
missing at depth `k`. The geometric factor tends to zero, so the intersection
of all the ranges has density zero in each such class.

For `M = 5040`, the 40 even abundant gcd classes occupy 888 residues. Hence
the integers without arbitrarily long finite aliquot prehistories have lower
density at least `37/210`. The preimage conjecture of Erdős #955 remains open.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)
open scoped Topology

/-- The integers admitting an aliquot prehistory of every finite length. -/
def persistentAliquotRange : Set ℕ := ⋂ k : ℕ, Set.range (s^[k])

/-- Split a set of known density at each cutoff into the part in `A` and the
part outside `A`. Their upper and lower densities together cover the density. -/
private theorem sub_upperDensity_inter_le_lowerDensity_inter_compl
    {C : Set ℕ} {c : ℝ} (hC : C.HasDensity c) (A : Set ℕ) :
    c - (C ∩ A).upperDensity ≤ (C ∩ Aᶜ).lowerDensity := by
  classical
  have hsplit : (C ∩ A).partialDensity Set.univ + (C ∩ Aᶜ).partialDensity Set.univ =
      C.partialDensity Set.univ := by
    funext X
    simp only [Pi.add_apply, partialDensity_eq_filter, ← add_div, ← Nat.cast_add]
    congr 2
    simpa only [filter_filter, Set.mem_inter_iff, Set.mem_compl_iff] using
      (card_filter_add_card_filter_not (s := (range X).filter (· ∈ C)) (· ∈ A))
  apply sub_le_iff_le_add'.mpr
  calc
    c = liminf (C.partialDensity Set.univ) atTop := hC.liminf_eq.symm
    _ = liminf ((C ∩ A).partialDensity Set.univ + (C ∩ Aᶜ).partialDensity Set.univ) atTop :=
      congrArg (fun f => liminf f atTop) hsplit.symm
    _ ≤ _ := liminf_add_le
      (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
      (isBoundedUnder_of ⟨1, (C ∩ A).partialDensity_le_one Set.univ⟩)
      (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
      (isCoboundedUnder_ge_of_le atTop ((C ∩ Aᶜ).partialDensity_le_one Set.univ))

/-- Add the missing proportions in a finite selection of even abundant gcd
classes for the `k`th iterate of the aliquot sum. -/
theorem sum_le_lowerDensity_compl_range_iterate_s {M : ℕ} (hM : 0 < M) (D : Finset ℕ)
    (hdM : ∀ d ∈ D, d ∣ M) (he : ∀ d ∈ D, Even d) (hab : ∀ d ∈ D, d < s d) (k : ℕ) :
    ∑ d ∈ D, ((M / d).totient : ℝ) / M * (1 - ((d : ℝ) / s d) ^ k) ≤
      (Set.range (s^[k]))ᶜ.lowerDensity := by
  refine (sum_le_sum fun d hd => ?_).trans
    (sum_lowerDensity_fibers_le (M.gcd ·) (Set.range (s^[k]))ᶜ D)
  rw [mul_sub, mul_one]
  have hbound := upperDensity_gcdClass_range_iterate_s_le hM (hdM d hd) (he d hd)
    ((Nat.zero_le d).trans_lt (hab d hd)) k
  exact (sub_le_sub_left hbound _).trans
    (sub_upperDensity_inter_le_lowerDensity_inter_compl (hasDensity_gcdClass hM (hdM d hd))
      (Set.range (s^[k])))

/-- In the gcd class of an even abundant divisor, the integers with arbitrarily
long finite aliquot prehistories have natural density zero. -/
theorem hasDensity_zero_gcdClass_inter_persistentAliquotRange {M d : ℕ} (hM : 0 < M)
    (hdM : d ∣ M) (he : Even d) (hab : d < s d) :
    ({y : ℕ | M.gcd y = d} ∩ persistentAliquotRange).HasDensity 0 := by
  let C := {y : ℕ | M.gcd y = d}
  have hs : 0 < s d := (Nat.zero_le d).trans_lt hab
  have hr : (d : ℝ) / s d < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hs)).mpr (Nat.cast_lt.mpr hab)
  have hgeom : Tendsto (fun k : ℕ => ((M / d).totient : ℝ) / M * ((d : ℝ) / s d) ^ k)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
        (((M / d).totient : ℝ) / M)
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := (hgeom.eventually_lt_const hε).exists
  have hsub : C ∩ persistentAliquotRange ⊆ C ∩ Set.range (s^[k]) :=
    fun _ hy => ⟨hy.1, Set.mem_iInter.mp hy.2 k⟩
  have hlim := eventually_lt_of_limsup_lt
    ((upperDensity_gcdClass_range_iterate_s_le hM hdM he hs k).trans_lt hk)
    (isBoundedUnder_of ⟨1, (C ∩ Set.range (s^[k])).partialDensity_le_one Set.univ⟩)
  exact hlim.mono fun X hX => (partialDensity_mono_nat hsub X).trans_lt hX

/-- Every selected even abundant gcd class contributes its entire density to
the lower density of the complement of the persistent range. -/
theorem sum_totient_le_lowerDensity_compl_persistentAliquotRange {M : ℕ} (hM : 0 < M)
    (D : Finset ℕ) (hdM : ∀ d ∈ D, d ∣ M) (he : ∀ d ∈ D, Even d)
    (hab : ∀ d ∈ D, d < s d) :
    (1 / (M : ℝ)) * ∑ d ∈ D, ((M / d).totient : ℝ) ≤ persistentAliquotRangeᶜ.lowerDensity := by
  rw [mul_sum]
  refine (sum_le_sum fun d hd => ?_).trans
    (sum_lowerDensity_fibers_le (M.gcd ·) persistentAliquotRangeᶜ D)
  have hz : ({y : ℕ | M.gcd y = d} ∩ persistentAliquotRange).upperDensity = 0 :=
    (hasDensity_zero_gcdClass_inter_persistentAliquotRange hM (hdM d hd) (he d hd)
      (hab d hd)).limsup_eq
  have h := sub_upperDensity_inter_le_lowerDensity_inter_compl (hasDensity_gcdClass hM (hdM d hd))
    persistentAliquotRange
  rw [hz, sub_zero] at h
  rw [one_div, ← div_eq_inv_mul]
  exact h

/-- The even abundant gcd classes modulo 5040 account for `888/5040 = 37/210`
of the residues. -/
theorem thirty_seven_div_210_le_lowerDensity_compl_persistentAliquotRange :
    (37 / 210 : ℝ) ≤ persistentAliquotRangeᶜ.lowerDensity := by
  let D := evenAbundantDivisors 5040
  have hsum : ∑ d ∈ D, (5040 / d).totient = 888 := by decide +kernel
  calc
    (37 / 210 : ℝ) = (1 / 5040 : ℝ) * ∑ d ∈ D, ((5040 / d).totient : ℝ) := by
      rw [← Nat.cast_sum, hsum]
      norm_num
    _ ≤ _ := sum_totient_le_lowerDensity_compl_persistentAliquotRange (by decide : 0 < 5040) D
      (fun _ hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
      (fun _ hd => (mem_filter.mp hd).2.1) (fun _ hd => (mem_filter.mp hd).2.2)

end ErdosSwarm.Erdos955
