import ErdosSwarm.Erdos955AliquotTwoSquares

/-!
# Periodic covers of aliquot preimages

The exception to `s n ≡ -n` modulo a fixed positive modulus has upper Buck
density zero by the prime-square sieve. Reflecting a periodic cover of a target
and adding a periodic cover of this exception gives a cover of the preimage.
Iterating gives a partial case of Erdős problem 955 for every fixed iterate.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma

/-- The empty set has the empty periodic cover at every tolerance. -/
theorem hasBuckDensityZero_empty : HasBuckDensityZero ∅ := by
  intro ε hε
  refine ⟨1, fun _ => False, 0, Nat.zero_lt_one, fun _ => rfl, Set.empty_subset _, ?_, hε⟩
  simp

/-- The union of two periodic sets has a common period and a density bounded
by the sum of their densities. -/
theorem periodic_union_density {P Q : ℕ → Prop} {m k : ℕ} {a b : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hP : Function.Periodic P m) (hQ : Function.Periodic Q k)
    (ha : {n | P n}.HasDensity a) (hb : {n | Q n}.HasDensity b) :
    ∃ d, Function.Periodic (fun n => P n ∨ Q n) (m * k) ∧
      {n | P n ∨ Q n}.HasDensity d ∧ d ≤ a + b := by
  classical
  have hper : Function.Periodic (fun n => P n ∨ Q n) (m * k) := by
    intro n
    have hPm : Function.Periodic P (m * k) := mul_comm k m ▸ hP.nat_mul k
    exact congrArg₂ Or (hPm n) (hQ.nat_mul m n)
  have hd := ErdosSwarm.Erdos929.hasDensity_of_periodic (Nat.mul_pos hm hk) hper
  exact ⟨_, hper, hd, le_of_tendsto_of_tendsto' hd (ha.add hb) fun N =>
    partialDensity_le_add_of_subset_union
      (B := {n | P n}) (E := {n | Q n}) Set.Subset.rfl N⟩

/-- Uniting two periodic covers in a common period bounds the density by their sum. -/
theorem HasBuckDensityZero.union {A B : Set ℕ} (hA : HasBuckDensityZero A)
    (hB : HasBuckDensityZero B) : HasBuckDensityZero (A ∪ B) := by
  intro ε hε
  obtain ⟨m, P, a, hm, hP, hAP, ha, hlt⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨k, Q, b, hk, hQ, hBQ, hb, hlt'⟩ := hB (ε / 2) (half_pos hε)
  obtain ⟨d, hper, hd, hab⟩ := periodic_union_density hm hk hP hQ ha hb
  exact ⟨m * k, _, d, Nat.mul_pos hm hk, hper, Set.union_subset_union hAP hBQ, hd, by linarith⟩

/-- A finite union of sets of upper Buck density zero has upper Buck density zero. -/
theorem hasBuckDensityZero_biUnion_finset {ι : Type*} (I : Finset ι) (A : ι → Set ℕ)
    (hA : ∀ i ∈ I, HasBuckDensityZero (A i)) : HasBuckDensityZero (⋃ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hasBuckDensityZero_empty
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA i (mem_insert_self _ _)).union (ih fun j hj => hA j (mem_insert_of_mem hj))

/-- Outside the divisor-sum exception, membership of an aliquot value in a periodic
set is determined by the reflected residue of the input. -/
theorem periodic_s_iff_reflected {P : ℕ → Prop} {m n : ℕ} (hP : Function.Periodic P m)
    (hd : m ∣ σ 1 n) : P (s n) ↔ P (-(n : ZMod m)).val := by
  rw [← s_cast_eq_neg_of_dvd_sigma_one hd, ZMod.val_natCast, hP.map_mod_nat]

/-- Reflecting a periodic set modulo its period preserves its natural density. -/
theorem hasDensity_reflected_of_periodic {P : ℕ → Prop} {m : ℕ} {d : ℝ} (hm : 0 < m)
    (hP : Function.Periodic P m) (hd : {n | P n}.HasDensity d) :
    {n : ℕ | P (-(n : ZMod m)).val}.HasDensity d := by
  apply hasDensity_of_agree_off (hasDensity_aliquot_of_periodic hm hP hd)
    (hasDensity_zero_not_dvd_sigma_one hm)
  intro n hn
  exact (periodic_s_iff_reflected hP (not_not.mp hn)).symm

/-- Reflect a periodic cover of the target and cover the exceptional inputs separately. -/
theorem HasBuckDensityZero.preimage_s {A : Set ℕ} (hA : HasBuckDensityZero A) :
    HasBuckDensityZero (s ⁻¹' A) := by
  intro ε hε
  obtain ⟨m, P, a, hm, hP, hAP, ha, hlt⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨k, Q, b, hk, hQ, hEQ, hb, hlt'⟩ :=
    hasBuckDensityZero_not_dvd_sigma_one hm (ε / 2) (half_pos hε)
  have href : Function.Periodic (fun n : ℕ => P (-(n : ZMod m)).val) m := by
    intro n
    simp
  obtain ⟨d, hper, hd, hab⟩ := periodic_union_density hm hk href hQ
    (hasDensity_reflected_of_periodic hm hP ha) hb
  refine ⟨m * k, _, d, Nat.mul_pos hm hk, hper, ?_, hd, by linarith⟩
  intro n hn
  by_cases h : m ∣ σ 1 n
  · exact Or.inl ((periodic_s_iff_reflected hP h).mp (hAP hn))
  · exact Or.inr (hEQ h)

/-- Every fixed aliquot iterate preserves upper Buck density zero under preimages. -/
theorem HasBuckDensityZero.preimage_iterate_s {A : Set ℕ} (hA : HasBuckDensityZero A) (k : ℕ) :
    HasBuckDensityZero (s^[k] ⁻¹' A) := by
  induction k with
  | zero => exact hA
  | succ k ih => exact ih.preimage_s

end ErdosSwarm.Erdos955
