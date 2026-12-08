import ErdosSwarm.Erdos28FamilyFourfoldMass
import ErdosSwarm.Erdos28PositiveSumsetDensity
import ErdosSwarm.Erdos955PrimeDivisorSieve

/-!
# Lower density of monochromatic fourfold sums for Erdős problem 28

Suppose the ordered representation count in each of `r` classes is at most `M`.
Each sum contributes at most `r M²` to their total fourfold square mass. The
linear lower bound for that mass therefore gives a lower density for the sums
with four representations in a single class. Taking the two parity classes
gives a positive lower density of even sums with four representations.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset Filter
open scoped Pointwise

/-- Each sum below the cutoff that has four representations in some class
contributes at most `M²` per class to the total square mass. -/
theorem sum_fourfoldSquareMass_le_mul_prefixCount {r M : ℕ} (C : Fin r → Set ℕ)
    (hcap : ∀ i s, sumRep (C i) s ≤ M) (X : ℕ) :
    ∑ i, fourfoldSquareMass (C i) X ≤
      r * M ^ 2 * prefixCount {s : ℕ | ∃ i, 4 ≤ sumRep (C i) s} X := by
  classical
  let H := {s : ℕ | ∃ i, 4 ≤ sumRep (C i) s}
  let T := (range X).filter (· ∈ H)
  have hcard : T.card = prefixCount H X := by
    rw [← Set.ncard_coe_finset, prefixCount]
    congr 1
    ext s
    simp [T, and_comm]
  calc
    _ ≤ ∑ _i : Fin r, T.card * M ^ 2 := by
      apply sum_le_sum
      intro i _
      let S := (range X).filter (fun s => 4 ≤ sumRep (C i) s)
      have hsub : S ⊆ T := monotone_filter_right _ fun _ _ hs => ⟨i, hs⟩
      calc
        fourfoldSquareMass (C i) X ≤ S.card * M ^ 2 :=
          sum_le_card_nsmul _ _ _ fun s _ => Nat.pow_le_pow_left (hcap i s) 2
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ = _ := by simp [hcard, H, Nat.mul_comm, Nat.mul_assoc]

/-- A lower square-mass coefficient `c` gives the density coefficient
`c / (r M²)` for sums with four ordered representations in some class. -/
theorem div_le_lowerDensity_exists_four_le_sumRep {r M : ℕ} (C : Fin r → Set ℕ)
    {d c : ℝ} (hd : d < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity) (m : ℕ) (hc : 0 ≤ c)
    (hgap : 2 * (r : ℝ) * 4 ^ m * c + 4 * (r : ℝ) ^ 2 < ((m : ℝ) + 1) * d)
    (hr : 0 < r) (hM : 0 < M) (hcap : ∀ i s, sumRep (C i) s ≤ M) :
    c / ((r : ℝ) * (M : ℝ) ^ 2) ≤ {s : ℕ | ∃ i, 4 ≤ sumRep (C i) s}.lowerDensity := by
  let H := {s : ℕ | ∃ i, 4 ≤ sumRep (C i) s}
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (H.partialDensity_le_one Set.univ)) ?_
  filter_upwards [eventually_le_family_fourfoldSquareMass_div C hd m hc hgap] with X hmass
  apply (div_le_iff₀ (by positivity)).mpr
  have hcount : ∑ i, (fourfoldSquareMass (C i) X : ℝ) ≤
      (r : ℝ) * (M : ℝ) ^ 2 * prefixCount H X := by
    exact_mod_cast sum_fourfoldSquareMass_le_mul_prefixCount C hcap X
  calc
    c ≤ _ := hmass
    _ ≤ ((r : ℝ) * (M : ℝ) ^ 2 * prefixCount H X) / X :=
      div_le_div_of_nonneg_right hcount (Nat.cast_nonneg X)
    _ = H.partialDensity Set.univ X * ((r : ℝ) * (M : ℝ) ^ 2) := by
      simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, prefixCount]
      ring

/-- If the sumset of a finite union has positive lower density and the
representation counts in its classes are bounded, the monochromatic fourfold
sums have positive lower density. The classes may overlap. -/
theorem lowerDensity_exists_four_le_sumRep_pos {r M : ℕ} (C : Fin r → Set ℕ)
    (hA : 0 < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity)
    (hcap : ∀ i s, sumRep (C i) s ≤ M) :
    0 < {s : ℕ | ∃ i, 4 ≤ sumRep (C i) s}.lowerDensity := by
  have hr : 0 < r := by
    by_contra! hz
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hz
    have he : (∅ : Set ℕ).lowerDensity = 0 := (Set.HasDensity.empty Set.univ).liminf_eq
    simp [he] at hA
  obtain ⟨d, hd, hdA⟩ := exists_between hA
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 * (r : ℝ) ^ 2 + 1) / d)
  let D : ℝ := 2 * r * 4 ^ m
  have hD : 0 < D := by dsimp [D]; positivity
  have hgap : D * D⁻¹ + 4 * (r : ℝ) ^ 2 < ((m : ℝ) + 1) * d := by
    rw [mul_inv_cancel₀ hD.ne']
    linarith only [(div_lt_iff₀ hd).mp hm, hd]
  have hbound := div_le_lowerDensity_exists_four_le_sumRep C hdA m (inv_pos.mpr hD).le hgap
    hr (Nat.succ_pos M) (fun i s => (hcap i s).trans (Nat.le_succ M))
  exact lt_of_lt_of_le (by positivity) hbound

/-- The sums with four ordered representations that come from a single parity
class are even, so the even fourfold sums have positive lower density. -/
theorem lowerDensity_even_four_le_sumRep_pos (A : Set ℕ) {M : ℕ}
    (hA : 0 < (A + A).lowerDensity) (hcap : ∀ s, sumRep A s ≤ M) :
    0 < {s : ℕ | Even s ∧ 4 ≤ sumRep A s}.lowerDensity := by
  obtain ⟨C, hUnion, hmono, heven⟩ := exists_parity_classes_sumRep A
  have h := lowerDensity_exists_four_le_sumRep_pos C (by rwa [hUnion])
    fun i s => (hmono i s).trans (hcap s)
  apply h.trans_le (Erdos955.lowerDensity_mono_nat ?_)
  rintro s ⟨i, hs⟩
  exact ⟨heven i s (by omega), hs.trans (hmono i s)⟩

/-- A cofinite sumset with a global representation cap has a positive lower
density of even targets admitting four ordered representations. -/
theorem lowerDensity_even_four_le_sumRep_pos_of_cofinite (A : Set ℕ) {M : ℕ}
    (hA : (A + A)ᶜ.Finite) (hcap : ∀ s, sumRep A s ≤ M) :
    0 < {s : ℕ | Even s ∧ 4 ≤ sumRep A s}.lowerDensity :=
  lowerDensity_even_four_le_sumRep_pos A
    (by rw [lowerDensity_eq_one_of_finite_compl hA]; exact zero_lt_one) hcap

end ErdosSwarm.Erdos28
