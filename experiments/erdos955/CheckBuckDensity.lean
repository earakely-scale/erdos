import ErdosSwarm

/-! # Root-import checks for periodic covers in Erdős #955 -/

namespace CheckBuckDensity

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma

example (A : Set ℕ) : HasBuckDensityZero A ↔
    ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (P : ℕ → Prop) (d : ℝ),
      0 < m ∧ Function.Periodic P m ∧ A ⊆ {n | P n} ∧ {n | P n}.HasDensity d ∧ d < ε :=
  Iff.rfl

example {A B : Set ℕ} (h : A ⊆ B) (hB : HasBuckDensityZero B) : A.HasDensity 0 :=
  (hB.mono h).hasDensity_zero

example {ι : Type*} (I : Finset ι) (A : ι → Set ℕ) (h : ∀ i ∈ I, HasBuckDensityZero (A i)) :
    HasBuckDensityZero (⋃ i ∈ I, A i) :=
  hasBuckDensityZero_biUnion_finset I A h

example {m : ℕ} (hm : 0 < m) : HasBuckDensityZero {n : ℕ | ¬m ∣ σ 1 n} :=
  hasBuckDensityZero_not_dvd_sigma_one hm

example : {n : ℕ | ¬1 ∣ σ 1 n} = ∅ := by simp

example {A : Set ℕ} (hA : HasBuckDensityZero A) (k : ℕ) :
    HasBuckDensityZero (s^[k] ⁻¹' A) := hA.preimage_iterate_s k

example {A : Set ℕ} (hA : HasBuckDensityZero A) :
    (s^[0] ⁻¹' A).HasDensity 0 ∧ (s^[2] ⁻¹' A).HasDensity 0 :=
  ⟨(hA.preimage_iterate_s 0).hasDensity_zero, (hA.preimage_iterate_s 2).hasDensity_zero⟩

private theorem periodic_two : Function.Periodic (fun n : ℕ => (n : ZMod 5) = 2) 5 := by
  intro n
  simp [show (5 : ZMod 5) = 0 by decide]

private theorem density_two : {n : ℕ | (n : ZMod 5) = 2}.HasDensity (1 / 5) := by
  have hc : Nat.count (fun n : ℕ => (n : ZMod 5) = 2) 5 = 1 := by decide
  simpa only [hc, Nat.cast_one, Nat.cast_ofNat] using
    ErdosSwarm.Erdos929.hasDensity_of_periodic (by decide : 0 < 5) periodic_two

example : {n : ℕ | (n : ZMod 5) = 3}.HasDensity (1 / 5) := by
  simpa only [ZMod.natCast_zmod_val, neg_eq_iff_eq_neg, show -(2 : ZMod 5) = 3 by decide]
    using hasDensity_reflected_of_periodic (by decide : 0 < 5) periodic_two density_two

example {n : ℕ} (hn : 5 ∣ σ 1 n) : ((s n : ZMod 5) = 2) ↔ (n : ZMod 5) = 3 := by
  rw [s_cast_eq_neg_of_dvd_sigma_one hn, neg_eq_iff_eq_neg, show -(2 : ZMod 5) = 3 by decide]

example : (s 38 : ZMod 5) = -(38 : ZMod 5) :=
  s_cast_eq_neg_of_dvd_sigma_one (by decide : 5 ∣ σ 1 38)

example : 38 % 5 = 3 ∧ s 38 % 5 = 2 := by decide

example : s 232 = 218 ∧ s^[2] 232 = 112 := by decide

#print axioms hasBuckDensityZero_not_dvd_sigma_one
#print axioms hasBuckDensityZero_biUnion_finset
#print axioms hasDensity_reflected_of_periodic
#print axioms HasBuckDensityZero.preimage_iterate_s

end CheckBuckDensity
