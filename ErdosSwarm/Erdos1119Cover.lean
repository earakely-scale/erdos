import Mathlib

/-!
# Countable covers in Erdős Problem 1119
-/

open Cardinal
open scoped Cardinal

namespace ErdosSwarm.Erdos1119

/-- Fewer than continuum many countable sets of complex numbers miss a common point. -/
theorem exists_forall_notMem_of_countable {ι : Type} (s : ι → Set ℂ)
    (hs : ∀ i, (s i).Countable) (hι : #ι < 𝔠) : ∃ z : ℂ, ∀ i, z ∉ s i := by
  have hsup : (⨆ i, #(s i)) ≤ ℵ₀ := ciSup_le' fun i => (hs i).le_aleph0
  have hsmall : #(⋃ i, s i) < 𝔠 :=
    (mk_iUnion_le s).trans_lt (Cardinal.mul_lt_of_lt aleph0_le_continuum hι
      (hsup.trans_lt aleph0_lt_continuum))
  by_contra! hcover
  have h : (⋃ i, s i) = Set.univ :=
    Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr (hcover z)
  exact hsmall.ne (by rw [h, mk_univ_complex])

end ErdosSwarm.Erdos1119
