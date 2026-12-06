import ErdosSwarm.Erdos955UntouchableGcd

/-!
# Adding the gcd-class bounds for untouchable numbers

At each strict cutoff the counts in distinct gcd classes add. Taking a liminf
therefore bounds the lower natural density of the untouchables from below by
the sum of the lower bounds for any finite selection of even abundant classes.
At modulus 5040, the sum over all 40 such divisors exceeds `1/20`.

The pinned Formal Conjectures statement for Erdős #418 cites Banks and Luca,
*Nonaliquots and Robbins numbers* (2005), for the bound `1/48`, and Chen and
Zhao, *Nonaliquot numbers* (2011), for `0.06`.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open _root_.Erdos955 (s)

/-- At every cutoff, the partial density over finitely many fibers equals the
sum of the partial densities over the individual fibers. -/
theorem partialDensity_finset_fibers {ι : Type*} (f : ℕ → ι) (S : Set ℕ)
    (D : Finset ι) (X : ℕ) :
    {n : ℕ | f n ∈ D ∧ n ∈ S}.partialDensity Set.univ X =
      ∑ d ∈ D, {n : ℕ | f n = d ∧ n ∈ S}.partialDensity Set.univ X := by
  classical
  simp only [partialDensity_eq_filter, ← sum_div, ← Nat.cast_sum]
  congr 2
  simpa only [Set.mem_ofPred_eq, filter_filter, and_comm] using
    (sum_card_fiberwise_eq_card_filter ((range X).filter (· ∈ S)) D f).symm

/-- Add the lower natural densities of disjoint fibers in a set of naturals. -/
theorem sum_lowerDensity_fibers_le {ι : Type*} (f : ℕ → ι) (S : Set ℕ) (D : Finset ι) :
    ∑ d ∈ D, {y : ℕ | f y = d ∧ y ∈ S}.lowerDensity ≤ S.lowerDensity := by
  classical
  let A (d : ι) : Set ℕ := {y | f y = d ∧ y ∈ S}
  let B (T : Finset ι) : Set ℕ := {y | f y ∈ T ∧ y ∈ S}
  suffices h : ∑ d ∈ D, (A d).lowerDensity ≤ (B D).lowerDensity from
    h.trans (lowerDensity_mono_nat fun _ hy => hy.2)
  induction D using Finset.induction_on with
  | empty => simpa only [sum_empty] using (B ∅).lowerDensity_nonneg
  | insert d D hd ih =>
    rw [sum_insert hd]
    have hadd : (B (insert d D)).partialDensity Set.univ =
        (A d).partialDensity Set.univ + (B D).partialDensity Set.univ := by
      funext X
      simp only [Pi.add_apply, B, A, partialDensity_finset_fibers, sum_insert hd]
    refine (add_le_add (le_refl (A d).lowerDensity) ih).trans ?_
    unfold Set.lowerDensity
    rw [hadd]
    exact le_liminf_add
      (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
      (isBoundedUnder_of ⟨1, (A d).partialDensity_le_one Set.univ⟩)
      (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
      (isCoboundedUnder_ge_of_le atTop ((B D).partialDensity_le_one Set.univ))

/-- Any finite selection of even abundant divisors contributes disjoint gcd
classes to the lower natural density of the untouchables. -/
theorem sum_le_lowerDensity_untouchable {M : ℕ} (hM : 0 < M) (D : Finset ℕ)
    (hdM : ∀ d ∈ D, d ∣ M) (he : ∀ d ∈ D, Even d) (hab : ∀ d ∈ D, d < s d) :
    ∑ d ∈ D, ((M / d).totient : ℝ) / M * (1 - (d : ℝ) / s d) ≤
      {y : ℕ | y.IsUntouchable}.lowerDensity :=
  (sum_le_sum fun d hd => le_lowerDensity_untouchable_gcdClass hM
    (hdM d hd) (he d hd) (hab d hd)).trans
      (sum_lowerDensity_fibers_le (M.gcd ·) {y | y.IsUntouchable} D)

/-- The full selection of even abundant divisors for a given modulus. -/
def evenAbundantDivisors (M : ℕ) : Finset ℕ :=
  M.divisors.filter fun d => Even d ∧ d < s d

/-- At modulus 5040 the exact rational class sum certifies a lower natural
density of at least one twentieth. -/
theorem one_div_20_le_lowerDensity_untouchable :
    (1 / 20 : ℝ) ≤ {y : ℕ | y.IsUntouchable}.lowerDensity := by
  let D := evenAbundantDivisors 5040
  have hD (d : ℕ) (hd : d ∈ D) : d ∣ 5040 ∧ Even d ∧ d < s d := by
    obtain ⟨hdvd, he, hab⟩ := mem_filter.mp hd
    exact ⟨Nat.dvd_of_mem_divisors hdvd, he, hab⟩
  have hq : (50171 / 1000000 : ℚ) ≤ ∑ d ∈ D,
      (((5040 / d).totient : ℚ) / 5040) * (1 - (d : ℚ) / s d) := by
    decide +kernel
  calc
    (1 / 20 : ℝ) ≤ 50171 / 1000000 := by norm_num
    _ ≤ ∑ d ∈ D, (((5040 / d).totient : ℝ) / 5040) * (1 - (d : ℝ) / s d) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
        Rat.cast_one, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hq
    _ ≤ _ := sum_le_lowerDensity_untouchable (by decide : 0 < 5040) D
      (fun d hd => (hD d hd).1) (fun d hd => (hD d hd).2.1) (fun d hd => (hD d hd).2.2)

end ErdosSwarm.Erdos955
