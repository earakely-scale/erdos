import ErdosSwarm

/-! Root-import checks for prime reciprocal sums used in the aliquot sieve. -/

namespace CheckPrimeReciprocals

open Finset ErdosSwarm.Erdos955

example {m : ℕ} (hm : 0 < m) {a : ZMod m} (ha : IsUnit a) :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p : ZMod m) = a then (1 : ℝ) / p else 0) :=
  not_summable_prime_reciprocals_in_residueClass hm ha

example {m : ℕ} (hm : 0 < m) {a : ZMod m} (ha : IsUnit a) (Y : ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Y < p ∧ (p : ZMod m) = a) ∧
      B < ∑ p ∈ S, (p : ℝ)⁻¹ :=
  exists_finset_prime_reciprocals_in_residueClass_gt hm ha Y B

example (Y : ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Y < p ∧ (p : ZMod 4) = -1) ∧
      B < ∑ p ∈ S, (p : ℝ)⁻¹ :=
  exists_finset_prime_reciprocals_in_residueClass_gt (by decide) isUnit_one.neg Y B

example (Y : ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Y < p ∧ (p : ZMod 8) = 3) ∧
      B < ∑ p ∈ S, (p : ℝ)⁻¹ :=
  exists_finset_prime_reciprocals_in_residueClass_gt (by decide)
    ((ZMod.isUnit_iff_coprime 3 8).2 (by decide)) Y B

example : ((range 24).filter fun p : ℕ => p.Prime ∧ (p : ZMod 4) = -1 ∧ 7 < p) =
    {11, 19, 23} := by decide +kernel

example : (∑ p ∈ (range 24).filter (fun p : ℕ => p.Prime ∧ 3 < p ∧ (p : ZMod 8) = 3),
    (p : ℝ)⁻¹) = 30 / 209 := by
  rw [show (range 24).filter (fun p : ℕ => p.Prime ∧ 3 < p ∧ (p : ZMod 8) = 3) =
    {11, 19} by decide +kernel]
  norm_num

#print axioms not_summable_prime_reciprocals_in_residueClass
#print axioms exists_finset_prime_reciprocals_in_residueClass_gt

end CheckPrimeReciprocals
