import ErdosSwarm

/-! Root-import checks for aliquot-sum residue densities and Pollack's prime-target theorem. -/

namespace CheckAliquotResidues

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)

example {m : ℕ} (hm : 0 < m) :
    {n : ℕ | (s n : ZMod m) ∈ (∅ : Finset (ZMod m))}.HasDensity 0 := by
  simpa only [card_empty, Nat.cast_zero, zero_div] using hasDensity_aliquot_residues hm ∅

example {m : ℕ} [NeZero m] :
    {n : ℕ | (s n : ZMod m) ∈ (univ : Finset (ZMod m))}.HasDensity 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simpa only [card_univ, ZMod.card, div_self hm] using
    hasDensity_aliquot_residues (NeZero.pos m) univ

example : {n : ℕ | (s n : ZMod 1) ∈ ({0} : Finset (ZMod 1))}.HasDensity 1 := by
  simpa only [card_singleton, Nat.cast_one, div_one] using
    hasDensity_aliquot_residues (by decide : 0 < 1) {0}

example : {n : ℕ | (s n : ZMod 6) ∈ ({1, 2} : Finset (ZMod 6))}.HasDensity (1 / 3) := by
  have hcard : ({1, 2} : Finset (ZMod 6)).card = 2 := by decide
  convert hasDensity_aliquot_residues (by decide : 0 < 6) {1, 2} using 1
  norm_num [hcard]

example : {n : ℕ | (s n).Prime}.HasDensity 0 :=
  ErdosSwarm.Results.erdos_955_variants_pollack_primes

#print axioms ErdosSwarm.Erdos955.hasDensity_aliquot_residues
#print axioms ErdosSwarm.Results.erdos_955_variants_pollack_primes

end CheckAliquotResidues
