import ErdosSwarm.Erdos28WeakTail
import ErdosSwarm.Erdos39BoundedDifferences
import ErdosSwarm.WeakSidonEnergy
import FormalConjecturesForMathlib.Data.Set.Density

/-!
# Positive lower density of the sumset in Erdős problem 28

`isWeakSidon_tail_of_sumRep_le_three` gives a weak Sidon tail under an eventual
cap of three ordered representations. Each positive difference occurs at most
twice there. Applying `Erdos39.exists_sparse_pow_four_prefix_of_bounded_differences`
with that cap gives arbitrarily long intervals where the squared tail count is
small compared to the interval length. Every represented sum below the cutoff
uses two summands below it, so the lower density of `A + A` is zero.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

/-- Some prefix of length at least `m+1` has sumset density at most
`(56 + 2(M+1)²)/(m+1)`. The interval `[0,M]` accounts for the discarded summands. -/
private theorem exists_sparse_sumset_prefix (A : Set ℕ) {M : ℕ}
    (hweak : IsWeakSidon (A ∩ Set.Ici M)) (m : ℕ) :
    ∃ N : ℕ, m + 1 ≤ N ∧ (m + 1) * ((A + A) ∩ Set.Iio N).ncard ≤
      (56 + 2 * (M + 1) ^ 2) * N := by
  classical
  let S := (Ioc M (4 ^ (m + m))).filter (· ∈ A)
  have hS : IsWeakSidon (S : Set ℕ) := by
    apply hweak.subset
    intro a ha
    obtain ⟨hI, haA⟩ := mem_filter.mp ha
    exact ⟨haA, (mem_Ioc.mp hI).1.le⟩
  obtain ⟨j, hj, hsparse⟩ := Erdos39.exists_sparse_pow_four_prefix_of_bounded_differences S 2 m
    fun _ hd _ => hS.card_filter_add_mem_le_two hd
  let N : ℕ := 4 ^ (m + j)
  let T := S ∩ Icc 1 N
  have hT : (m + 1) * T.card ^ 2 ≤ 28 * N := hsparse
  have hmN : m + 1 ≤ N := (Nat.le_add_right m j).trans_lt (Nat.lt_pow_self (by decide : 1 < 4))
  have hNmax : N ≤ 4 ^ (m + m) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hj m)
  let P := range (M + 1) ∪ T
  have hP (a : ℕ) (ha : a ∈ A) (haN : a < N) : a ∈ P := by
    rcases le_or_gt a M with hlo | hhi
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hhi, haN.le.trans hNmax⟩, ha⟩,
         mem_Icc.mpr ⟨by omega, haN.le⟩⟩)
  have hcover : (A + A) ∩ Set.Iio N ⊆ ↑(P + P) := by
    rintro n ⟨⟨a, ha, b, hb, rfl⟩, hn⟩
    exact add_mem_add (hP a ha ((Nat.le_add_right a b).trans_lt hn))
      (hP b hb ((Nat.le_add_left b a).trans_lt hn))
  have hPcard : P.card ≤ M + 1 + T.card := by
    simpa only [card_range] using card_union_le (range (M + 1)) T
  have hcount : ((A + A) ∩ Set.Iio N).ncard ≤ 2 * T.card ^ 2 + 2 * (M + 1) ^ 2 := calc
    _ ≤ (P + P).card := by
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hcover (P + P).finite_toSet
    _ ≤ P.card ^ 2 := by simpa only [sq] using card_add_le (s := P) (t := P)
    _ ≤ (M + 1 + T.card) ^ 2 := Nat.pow_le_pow_left hPcard 2
    _ ≤ _ := by
      zify
      nlinarith only [sq_nonneg ((M : ℤ) + 1 - T.card)]
  refine ⟨N, hmN, ?_⟩
  calc
    _ ≤ (m + 1) * (2 * T.card ^ 2 + 2 * (M + 1) ^ 2) := Nat.mul_le_mul_left _ hcount
    _ = 2 * ((m + 1) * T.card ^ 2) + 2 * (M + 1) ^ 2 * (m + 1) := by ring
    _ ≤ 2 * (28 * N) + 2 * (M + 1) ^ 2 * N :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hT) (Nat.mul_le_mul_left _ hmN)
    _ = (56 + 2 * (M + 1) ^ 2) * N := by ring

/-- If all sufficiently large sums have at most three ordered representations,
the sumset has lower natural density zero. -/
theorem lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three (A : Set ℕ)
    (h : ∀ᶠ n : ℕ in atTop, sumRep A n ≤ 3) : (A + A).lowerDensity = 0 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  have hweak := isWeakSidon_tail_of_sumRep_le_three hM
  let C : ℕ := 56 + 2 * (M + 1) ^ 2
  have hlim : Tendsto (fun m : ℕ => (C : ℝ) / (m + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C : ℝ)
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) ((A + A).lowerDensity_nonneg)
  apply liminf_le_of_frequently_le _ (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
  rw [frequently_atTop]
  intro B
  obtain ⟨m, hBm, hmε⟩ := ((eventually_ge_atTop B).and (hlim.eventually_lt_const hε)).exists
  obtain ⟨N, hmN, hcount⟩ := exists_sparse_sumset_prefix A hweak m
  refine ⟨N, by omega, le_trans ?_ hmε.le⟩
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  apply (div_le_div_iff₀ hN (by positivity : 0 < (m : ℝ) + 1)).mpr
  rw [mul_comm _ ((m : ℝ) + 1)]
  exact_mod_cast hcount

/-- A sumset of positive lower natural density has arbitrarily large sums with
at least four ordered representations. -/
theorem frequently_four_le_sumRep_of_pos_lowerDensity (A : Set ℕ)
    (hA : 0 < (A + A).lowerDensity) : ∃ᶠ n : ℕ in atTop, 4 ≤ sumRep A n := by
  by_contra h
  have hthree : ∀ᶠ n : ℕ in atTop, sumRep A n ≤ 3 :=
    (not_frequently.mp h).mono fun _ hn => by omega
  exact hA.ne' (lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three A hthree)

/-- The ordered representation limsup is at least four whenever `A + A` has
positive lower natural density. -/
theorem four_le_limsup_sumRep_of_pos_lowerDensity (A : Set ℕ) (hA : 0 < (A + A).lowerDensity) :
    4 ≤ limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop := by
  apply le_limsup_of_frequently_le'
  exact (frequently_four_le_sumRep_of_pos_lowerDensity A hA).mono fun _ hn => by
    exact_mod_cast hn

end ErdosSwarm.Erdos28
